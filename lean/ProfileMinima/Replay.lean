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
  boundary env `Nine.condition_iff
    [`Nine.power_diff, `Nine.multiply_diff, `Nine.polynomial_row, `Nine.encode_coeff, `Nine.encode_degree, `Nine.unique_mod]
    [`Nine.table_cyclic, `Nine.projection]
  boundary env `Nine.all_lifts
    [`Nine.same_projection, `Nine.cyclic_flat, `Nine.layer_many, `Nine.layer_step, `Nine.six, `Nine.undo_six, `Nine.flat_power, `Nine.integral, `Nine.antidifference, `Nine.inject]
    [`Nine.table_profile, `Nine.table_cyclic]
  boundary env `Nine.table_cyclic
    [`Nine.seeds, `Nine.corrections, `Nine.propagate, `Nine.exchange, `Nine.band_six, `Nine.six, `Nine.scale_layer]
    [`Nine.projection, `Nine.close_first]
  boundary env `Nine.with_tests
    [`Nine.all_lifts, `Nine.table_profile, `Nine.table_cyclic, `Nine.layer_three, `Nine.layer_nine, `Nine.four_difference, `Nine.build_mod]
    [`Nine.table_costs, `Nine.minima]
  boundary env `Nine.correction_min
    [`Nine.even_exclusion, `Nine.odd_exclusion, `Nine.even_data, `Nine.odd_data, `Nine.six_needed]
    [`Nine.table_costs, `Nine.central_min, `Nine.table_profile]
  boundary env `Nine.first_bound
    [`Nine.first_at_target, `Nine.close_first, `Nine.projection, `Nine.norm_three, `Nine.Profile.project_odd, `Nine.first_lower, `Nine.with_tests, `Nine.correction_min]
    [`Nine.table_first, `Nine.table_mass, `Nine.table_costs]
  boundary env `Nine.mass_bound
    [`Nine.mass_at_target, `Nine.close_mass, `Nine.projection, `Nine.mass_lower, `Nine.with_tests, `Nine.central_min]
    [`Nine.table_first, `Nine.table_mass, `Nine.table_costs, `Nine.correction_min]
  boundary env `Nine.same_attainer
    [`Nine.first_bound, `Nine.mass_bound, `Nine.table_mirror, `Nine.table_first, `Nine.table_mass, `Nine.table_profile, `Nine.table_costs]
    [`Nine.low_costs]
  boundary env `Nine.per_residue
    [`Nine.minima, `Nine.first_bound, `Nine.mass_bound, `Nine.table_first, `Nine.table_mass, `Nine.cost_equiv, `Nine.original_iff, `Nine.literal, `Nine.size_formula, `Nine.condition_iff, `Nine.rotate_first, `Nine.rotate_mass]
    [`Nine.cover, `Nine.maximum_mass]
  boundary env `Nine.A9
    [`Nine.maxima_equiv, `Nine.first_expanded, `Nine.maximum_first, `Nine.first_bound, `Nine.cover, `Nine.low_cyclic, `Nine.low_profile, `Nine.low_costs, `Nine.condition_iff, `Nine.literal]
    [`Nine.maximum_mass]
  boundary env `Nine.B9
    [`Nine.maxima_equiv, `Nine.mass_expanded, `Nine.maximum_mass, `Nine.mass_bound, `Nine.cover, `Nine.low_cyclic, `Nine.low_profile, `Nine.low_costs, `Nine.condition_iff, `Nine.literal]
    [`Nine.maximum_first]
  boundary env `Nine.finite_terms
    [`Nine.attained, `Nine.well_founded_costs, `Nine.A9, `Nine.B9, `Nine.special_case, `Nine.powers_mod_six]
    [`Nine.same_attainer]

def projectModule (m : Name) : Bool := (`Nine).isPrefixOf m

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
  let src ← importModules #[{module := `Nine.Audit}] {}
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
