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
  boundary env `LeastLength.Graph.characterize
    [`LeastLength.Graph.attained, `LeastLength.Graph.ceiling, `LeastLength.Graph.entry_le, `LeastLength.Graph.left_gap, `LeastLength.Graph.right_gap]
    [`LeastLength.anchor, `LeastLength.closed_cross]
  boundary env `LeastLength.characterize
    [`LeastLength.mem_below, `LeastLength.mem_through, `LeastLength.covered, `LeastLength.outside, `LeastLength.excluded, `LeastLength.past_cutoff, `LeastLength.Graph.attained, `LeastLength.Graph.ceiling, `LeastLength.completed, `LeastLength.crossing_least, `LeastLength.identify]
    [`LeastLength.integer_bracket, `LeastLength.two_necessary]
  boundary env `LeastLength.integer_bracket
    [`LeastLength.lower_test, `LeastLength.criterion, `LeastLength.first_bounds, `LeastLength.empty_at, `LeastLength.Valid.pow_ph, `LeastLength.full_cost, `LeastLength.strict_full, `LeastLength.identify]
    [`LeastLength.compulsory, `LeastLength.two_necessary]
  boundary env `LeastLength.compulsory
    [`LeastLength.factors_dvd, `LeastLength.factor_count, `LeastLength.factors_odd, `LeastLength.U_dvd, `LeastLength.forced_dvd]
    [`LeastLength.graph_bounds, `LeastLength.first_missing, `LeastLength.two_necessary]
  boundary env `LeastLength.two_necessary
    [`LeastLength.signs_reduce, `LeastLength.series_dvd, `LeastLength.frobenius, `LeastLength.odd_quotient]
    [`LeastLength.compulsory, `LeastLength.graph_bounds]
  boundary env `LeastLength.finite_exact
    [`LeastLength.twice, `LeastLength.three_big, `LeastLength.cut_second, `LeastLength.second_automatic, `LeastLength.exact_second, `LeastLength.unchanged, `LeastLength.second_iff]
    [`LeastLength.read_first, `LeastLength.graph_bounds, `LeastLength.two_necessary]
  boundary env `LeastLength.certificate
    [`LeastLength.finite_exact, `LeastLength.first_missing, `LeastLength.exact_threshold, `LeastLength.downward, `LeastLength.count_below, `LeastLength.graph_bounds]
    [`LeastLength.two_necessary, `LeastLength.attained_minimum]
  boundary env `LeastLength.attained_minimum
    [`LeastLength.no_shorter, `LeastLength.necessity, `LeastLength.two_necessary, `LeastLength.all_shorter, `LeastLength.compulsory]
    [`LeastLength.finite_exact, `LeastLength.plateau, `LeastLength.dyadic_fit]
  boundary env `LeastLength.integer_minimum
    [`LeastLength.with_supply, `LeastLength.attained_minimum, `LeastLength.dyadic_fit, `LeastLength.dyadic_part, `LeastLength.two_necessary, `LeastLength.compulsory, `LeastLength.finite_exact]
    [`LeastLength.plateau, `LeastLength.graph_bounds, `LeastLength.crossing_least]
  boundary env `LeastLength.graph_minimum
    [`LeastLength.with_supply, `LeastLength.attained_minimum, `LeastLength.dyadic_fit, `LeastLength.two_necessary, `LeastLength.compulsory, `LeastLength.plateau, `LeastLength.read_first, `LeastLength.missing_bound, `LeastLength.downward, `LeastLength.whole_power]
    [`LeastLength.finite_exact, `LeastLength.three_big]

def projectModule (m : Name) : Bool := (`LeastLength).isPrefixOf m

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
  let src ← importModules #[{module := `LeastLength.Audit}] {}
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
