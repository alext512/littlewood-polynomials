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
  boundary env `Obstruction.Order.dvd
    [`Obstruction.Order.mixed, `Obstruction.falling, `Obstruction.expand_column, `Obstruction.undo]
    [`Obstruction.frob, `Obstruction.signed_mirror, `Obstruction.Search.computed]
  boundary env `Obstruction.quotient
    [`Obstruction.Order.cyclic, `Obstruction.Order.dvd, `Obstruction.iterate_step, `Obstruction.first_step, `Obstruction.reduce_zero, `Obstruction.frob, `Obstruction.low_remainder, `Obstruction.red_period, `Obstruction.mono_reduction, `Obstruction.grouped, `Obstruction.representative, `Obstruction.scale_mod]
    [`Obstruction.Search.computed, `Obstruction.size_formula]
  boundary env `Obstruction.necessary
    [`Obstruction.quotient, `Obstruction.signed_bound, `Obstruction.signed_parity, `Obstruction.Reads.total, `Obstruction.Reads.parity, `Obstruction.Reads.bound]
    [`Obstruction.Search.computed]
  boundary env `Obstruction.asymmetric
    [`Obstruction.necessary, `Obstruction.Layout.parity, `Obstruction.size_formula, `Obstruction.Pattern.no_pairs, `Obstruction.reads_mirror, `Obstruction.signed_mirror, `Obstruction.projection, `Obstruction.support, `Obstruction.block_signs]
    [`Obstruction.Search.computed, `Obstruction.Search.counts, `Obstruction.obstruction]
  boundary env `Obstruction.Search.counts
    [`Obstruction.Search.computed, `Obstruction.Search.complete, `Obstruction.Search.sound, `Obstruction.Search.Fits.bounds, `Obstruction.Search.distinct, `Obstruction.Search.family_next, `Obstruction.Search.first_iff]
    [`Obstruction.quotient, `Obstruction.projection]
  boundary env `Obstruction.displayed
    [`Obstruction.Search.computed, `Obstruction.admissible, `Obstruction.realize_vector, `Obstruction.shift_iff, `Obstruction.pascal, `Obstruction.fill_constraints, `Obstruction.Search.word_score]
    [`Obstruction.Search.counts, `Obstruction.Search.distinct, `Obstruction.necessary]
  boundary env `Obstruction.upper
    [`Obstruction.obstruction, `Obstruction.Search.none, `Obstruction.read_order, `Obstruction.Search.pattern_iff, `Obstruction.Search.computed, `Obstruction.projection, `Obstruction.necessary, `Obstruction.shift_iff, `Obstruction.pascal]
    [`Obstruction.asymmetric, `Obstruction.displayed]
  boundary env `Obstruction.at_bound
    [`Obstruction.upper, `Obstruction.asymmetric, `Obstruction.read_unique, `Obstruction.unique_vector, `Obstruction.Search.four_sets]
    [`Obstruction.Search.counts, `Obstruction.displayed]
  boundary env `Obstruction.maximum
    [`Obstruction.no_reflection, `Obstruction.exact_at, `Obstruction.upper, `Obstruction.asymmetric, `Obstruction.reflection_rule]
    [`Obstruction.scale, `Obstruction.displayed]
  boundary env `Obstruction.finite_obstruction
    [`Obstruction.scale, `Obstruction.even_of_dyadic, `Obstruction.upper, `Obstruction.at_bound, `Obstruction.candidates_card, `Obstruction.admissible, `Obstruction.unique_vector, `Obstruction.Search.counts]
    [`Obstruction.maximum]

def projectModule (m : Name) : Bool := (`Obstruction).isPrefixOf m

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
  let src ← importModules #[{module := `Obstruction.Audit}] {}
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
