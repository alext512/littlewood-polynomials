import Lean
import Lean.Replay

/-!
Run independently of the proof modules. Inspect the complete logical
declaration set, check the exact dependencies of selected proofs, then
replay their closure from an empty kernel environment. The compiler's
unsafe auxiliary entries are excluded and forbidden as dependencies.
-/
open Lean

abbrev Batch := Std.HashMap Name ConstantInfo

def allowed : List Name := [`propext,`Quot.sound,`Classical.choice]

def collectProof (env : Environment) (seeds : List Name) : IO Batch := do
  let mut todo := seeds
  let mut checked : Batch := {}
  while !todo.isEmpty do
    let decl := todo.head!
    todo := todo.tail!
    if checked.contains decl then continue
    let some ci := env.find? decl | throw (IO.userError s!"Missing {decl}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked {decl}")
    if let .axiomInfo _ := ci then
      unless allowed.contains decl do throw (IO.userError s!"Unexpected axiom {decl}")
    checked := checked.insert decl ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    if let .inductInfo val := ci then
      todo := val.all ++ val.ctors ++ todo
    if let .ctorInfo val := ci then
      todo := val.induct :: todo
  return checked

def boundary (env : Environment) (key : Name) (needed denied : List Name) : IO Unit := do
  let proof ← collectProof env [key]
  for n in needed do
    unless proof.contains n do throw (IO.userError s!"Missing {n} in {key}")
  for n in denied do
    if proof.contains n then throw (IO.userError s!"Unexpected {n} in {key}")
  let deps := allowed.filter (fun n => proof.contains n)
  IO.println s!"Checked {key} with {proof.size} dependencies including {deps}."
  IO.println s!"  Required {needed}"
  IO.println s!"  Excluded {denied}"

def inspectBoundaries (env : Environment) : IO Unit := do
  boundary env `Residues.average_value
    [`Residues.score_select, `Residues.duality, `Residues.select_site, `Residues.score_sum, `Residues.score_scale]
    [`Residues.schedule, `Residues.Positive]
  boundary env `Residues.take_last
    [`Residues.duality, `Residues.pull_commute, `Residues.score_select]
    [`Residues.Positive, `Residues.fixed_res]
  boundary env `Residues.product_sum
    [`Residues.over_range, `Residues.pair_slots, `Residues.cancels, `Residues.res_iff]
    [`Residues.Ready]
  boundary env `Residues.single
    [`Residues.extract, `Residues.pull_single, `Residues.single_sum, `Residues.take_last, `Residues.keeps]
    [`Residues.Ready, `Residues.joint]
  boundary env `Residues.joint
    [`Residues.extract, `Residues.pull_joint, `Residues.product_sum, `Residues.pair_slots]
    [`Residues.Ready, `Residues.single]
  boundary env `Residues.paired
    [`Residues.joint, `Residues.mean]
    [`Residues.single, `Residues.Ready]
  boundary env `Residues.ready
    [`Residues.single_factor, `Residues.pair_factor, `Residues.schedule, `Residues.mem_schedule]
    [`Residues.mass]
  boundary env `Residues.at_prime
    [`Residues.uniform, `Residues.single, `Residues.as_score, `Residues.cell_mean]
    [`Residues.joint, `Residues.product_sum]
  boundary env `Residues.at_product
    [`Residues.uniform, `Residues.single, `Residues.as_score, `Residues.cell_mean]
    [`Residues.joint, `Residues.product_sum]
  boundary env `Residues.joint_cells
    [`Residues.paired, `Residues.joint, `Residues.pull_joint]
    [`Residues.uniform]
  boundary env `Residues.output_value
    [`Residues.output, `Residues.modulate_value, `Residues.corrections]
    [`Residues.Centered, `Residues.Ready]
  boundary env `Residues.score_output
    [`Residues.score_modulate, `Residues.score_add, `Residues.score_scale, `Residues.score_sum]
    [`Residues.Centered, `Residues.Ready]
  boundary env `Residues.diagonal
    [`Residues.weighted, `Residues.single]
    [`Residues.paired, `Residues.joint]
  boundary env `Residues.cross
    [`Residues.paired, `Residues.product_sum, `Residues.pull_joint, `Residues.pair_slots]
    [`Residues.diagonal, `Residues.normalized]
  boundary env `Residues.collapse
    [`Residues.cross, `Residues.diagonal, `Residues.Centered]
    [`Residues.Budget]
  boundary env `Residues.unchanged
    [`Residues.against_fixed, `Residues.keeps, `Residues.score_output]
    [`Residues.cross, `Residues.collapse, `Residues.Budget]
  boundary env `Residues.removed
    [`Residues.score_output, `Residues.collapse, `Residues.weighted]
    [`Residues.Budget]
  boundary env `Residues.retained_class
    [`Residues.unchanged, `Residues.fixed_res, `Residues.retained]
    [`Residues.collapse]
  boundary env `Residues.removed_class
    [`Residues.removed_plain, `Residues.mean_times_cell, `Residues.collapse]
    [`Residues.Budget]
  boundary env `Residues.eq18
    [`Residues.at_prime, `Residues.at_product, `Residues.retained_class, `Residues.scaled_class, `Residues.ready, `Residues.schedule, `Residues.collapse, `Residues.cross, `Residues.diagonal]
    [`Residues.Budget, `Residues.atom, `Residues.bump, `Residues.liftWord]
  boundary env `Residues.kept_phase
    [`Residues.phase_table, `Residues.unchanged]
    [`Residues.removed_class]
  boundary env `Residues.removed_phase
    [`Residues.phase_table, `Residues.root_mean, `Residues.normalized]
    [`Residues.Budget]
  boundary env `Residues.removed_real
    [`Residues.removed_phase, `Residues.lift_output, `Residues.lift_chain, `Residues.lift_mass, `Residues.lift_centered, `Residues.lift_score]
    [`Residues.restored, `Residues.Budget]
  boundary env `Residues.restored
    [`Residues.removed_real]
    [`Residues.radius]
  boundary env `Residues.radius
    [`Residues.Budget, `Residues.chain_slack, `Residues.average_slack, `Residues.average_value, `Residues.corrections_bound, `Residues.modulate_value]
    [`Residues.Centered, `Residues.Ready, `Residues.joint]
  boundary env `Residues.bare_bias
    [`Residues.two_draws, `Residues.score_output, `Residues.bump]
    [`Residues.Ready, `Residues.at_prime]
  boundary env `Residues.with_pair
    [`Residues.removed_class, `Residues.bump_zero, `Residues.cross, `Residues.diagonal]
    [`Residues.bare_bias]

def projectModule (m : Name) : Bool := (`Residues).isPrefixOf m

def replayAll (src : Environment) (roots : List Name) : IO Unit := do
  let cs ← collectProof src roots
  let init ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some expected := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Standard dependency not found {n}")
    unless expected.type == used.type && expected.levelParams == used.levelParams do
      throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Axiom {n} agrees with the pinned Init."
  IO.println s!"Rechecking {cs.size} declarations including transitive dependencies."
  -- The kernel generates all four quotient primitives together.
  (← IO.getStdout).flush
  let queue := cs.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  let mut parts : Std.HashMap Nat Batch := {}
  for (n, ci) in queue do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    parts := parts.insert i ((parts.getD i {}).insert n ci)
  let mut kernel := (← mkEmptyEnvironment 0).toKernelEnv
  let mut total := 0
  let mut batches := 0
  for i in [:src.header.moduleNames.size] do
    let some part := parts[i]? | continue
    let next ← Environment.replay part (Environment.ofKernelEnv kernel)
    kernel := next.toKernelEnv
    batches := batches + 1
    total := total + part.size
    if batches % 250 == 0 then
      IO.println s!"Replayed {total} entries in {batches} batches."
      (← IO.getStdout).flush
  unless total == queue.size do throw (IO.userError "Incomplete replay queue")
  for (n,ci) in cs do
    let some checked := kernel.find? n | throw (IO.userError s!"Missing replay result {n}")
    unless checked.type == ci.type && checked.levelParams == ci.levelParams do
      throw (IO.userError s!"Changed type after replay {n}")
  IO.println s!"Kernel accepted {total} entries in {batches} batches. Verified {cs.size} types."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Residues.Audit}] {}
  let mut roots := []
  let mut projectCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless projectModule m do continue
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    pmods := pmods + 1
    projectCount := projectCount + count
  if projectCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Project proof includes {projectCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  inspectBoundaries src
  replayAll src roots
