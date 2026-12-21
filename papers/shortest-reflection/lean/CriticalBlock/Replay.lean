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
  boundary env `Block14.one
    [`Block14.Modular, `Block14.moment, `Block14.Position]
    [`Block14.sieve, `Block14.Pass, `Block14.Reflects]
  boundary env `Block14.three
    [`Block14.seed, `Block14.checked_pass, `Block14.checked, `Block14.tot_eq, `Block14.bin_eq]
    [`Block14.sieve, `Block14.Reflects]
  boundary env `Block14.four_plus
    [`Block14.plus, `Block14.checked_pass, `Block14.checked_reflects]
    [`Block14.sieve]
  boundary env `Block14.four_minus
    [`Block14.minus, `Block14.checked_pass, `Block14.checked_reflects]
    [`Block14.sieve]
  boundary env `Block14.linear_test
    [`Block14.dual_zero, `Block14.pair_inner, `Block14.rows_equal, `Block14.moment]
    [`Block14.sieve, `Block14.Starts]
  boundary env `Block14.predicts
    [`Block14.linear_test, `Block14.target_value, `Block14.valid]
    [`Block14.sieve, `Block14.Starts]
  boundary env `Block14.screen_hit
    [`Block14.update, `Block14.layer_hit, `Block14.shifted]
    [`Block14.valid, `Block14.Pass]
  boundary env `Block14.hit
    [`Block14.screen_hit, `Block14.predicts, `Block14.flag_hit, `Block14.starts_of_modular]
    [`Block14.Pass]
  boundary env `Block14.survives
    [`Block14.hit, `Block14.code_lt]
    [`Block14.Pass]
  boundary env `Block14.two
    [`Block14.excluded, `Block14.survives, `Block14.second_valid, `Block14.second_mask]
    [`Block14.Pass, `Block14.Same, `Block14.high, `Block14.low]
  boundary env `Block14.no_minus
    [`Block14.excluded, `Block14.survives, `Block14.negative_valid, `Block14.negative_mask]
    [`Block14.Pass, `Block14.Same, `Block14.high, `Block14.low]
  boundary env `Block14.code_determines
    [`Block14.on_seen, `Block14.unique_residue, `Block14.same_start, `Block14.predicts, `Block14.mate_twice]
    [`Block14.sieve, `Block14.Pass]
  boundary env `Block14.plus_only
    [`Block14.positive_valid, `Block14.positive_mask, `Block14.survives, `Block14.code_determines, `Block14.low_case, `Block14.high_case, `Block14.either_bit]
    [`Block14.Pass, `Block14.no_minus]
  boundary env `Block14.imbalance
    [`Block14.plus_only, `Block14.same_tot]
    [`Block14.Pass, `Block14.no_minus]
  boundary env `Block14.no_plus
    [`Block14.imbalance, `Block14.Pass]
    [`Block14.no_minus]
  boundary env `Block14.no_reflection
    [`Block14.no_plus, `Block14.no_minus]
    [`Block14.seed]
  boundary env `Block14.decisive
    [`Block14.one, `Block14.two, `Block14.no_reflection, `Block14.three, `Block14.four_plus, `Block14.four_minus]
    [`Block14.width, `Block14.First]
  boundary env `Block14.first_ordinary
    [`Block14.three, `Block14.one, `Block14.two]
    [`Block14.no_plus, `Block14.no_minus, `Block14.four_plus, `Block14.four_minus]
  boundary env `Block14.first_reflected
    [`Block14.first_ordinary, `Block14.no_reflection, `Block14.four_plus, `Block14.four_minus]
    [`Block14.decisive]
  boundary env `Block14.minima
    [`Block14.first_ordinary, `Block14.first_reflected, `Block14.width, `Block14.Feasible, `Block14.EitherSign, `Block14.one, `Block14.two, `Block14.no_reflection, `Block14.three, `Block14.four_plus, `Block14.four_minus]
    [`Block14.leading]

def projectModule (m : Name) : Bool := (`Block14).isPrefixOf m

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
  let src ← importModules #[{module := `Block14.Audit}] {}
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
