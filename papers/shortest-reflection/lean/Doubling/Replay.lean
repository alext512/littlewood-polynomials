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
  boundary env `Reflection.triples
    [`Reflection.Layout.counts, `Reflection.count_periods, `Reflection.Signs.bound, `Reflection.Signs.residue, `Reflection.odd_options, `Reflection.shape_of_bounds]
    [`Reflection.Signed]
  boundary env `Reflection.center_swaps
    [`Reflection.Layout.center, `Reflection.Signed.weights, `Reflection.in_mate]
    [`Reflection.RowLaws]
  boundary env `Reflection.obstruction
    [`Reflection.triples, `Reflection.center_swaps, `Reflection.Triples.reject, `Reflection.Shape.difference, `Reflection.Shape.opposite]
    [`Reflection.Compulsory, `Reflection.HighLaw, `Reflection.Supplied]
  boundary env `Reflection.Exact.sign
    [`Reflection.Vanishes.move, `Reflection.expand, `Reflection.Signed.moved]
    [`Reflection.Supplied]
  boundary env `Reflection.doubling
    [`Reflection.double_signs, `Reflection.double_reflect, `Reflection.Vanishes.double_lower, `Reflection.Vanishes.leading, `Reflection.double_sum, `Reflection.Vanishes.move]
    [`Reflection.RowLaws, `Reflection.Compulsory]
  boundary env `Reflection.Compulsory.short
    [`Reflection.Vanishes.lower]
    [`Reflection.RowLaws]
  boundary env `Reflection.at_request
    [`Reflection.even_excluded, `Reflection.obstruction, `Reflection.least_pair, `Reflection.Supplied.odd, `Reflection.Compulsory.short, `Reflection.Possible.double, `Reflection.doubling]
    [`Reflection.HighLaw, `Reflection.Maximum]
  boundary env `Reflection.maximum_order
    [`Reflection.obstruction, `Reflection.HighLaw, `Reflection.Supplied]
    [`Reflection.Compulsory, `Reflection.doubling]
  boundary env `Reflection.eq4
    [`Reflection.interval, `Reflection.from_six, `Reflection.at_request, `Reflection.maximum_order, `Reflection.even_count]
    [`Reflection.Tests]
  boundary env `Reflection.failing_count
    [`Reflection.Four.failure, `Reflection.even_count]
    [`Reflection.Supplied]
  boundary env `Reflection.Tests.compulsory
    [`Reflection.Tests, `Reflection.combine, `Reflection.dyadic]
    [`Reflection.Signed]
  boundary env `Reflection.at_product
    [`Reflection.formula, `Reflection.J, `Reflection.dyadic_part, `Reflection.odd_J, `Reflection.Tests.compulsory, `Reflection.eq4, `Reflection.failing_count]
    [`Reflection.Freedom]
  boundary env `Reflection.small_pair
    [`Reflection.standard, `Reflection.nine, `Reflection.from_residue, `Reflection.rep_facts, `Reflection.Close.neg]
    [`Reflection.Invariant]
  boundary env `Reflection.shared_step
    [`Reflection.middle_residue, `Reflection.shift_preserves, `Reflection.Invariant.change]
    [`Reflection.Available]
  boundary env `Reflection.simultaneous
    [`Reflection.choose_local, `Reflection.small_pair, `Reflection.middle_exact, `Reflection.off_center, `Reflection.Invariant.middle, `Reflection.Close.mate_of, `Reflection.Pinned.bound]
    [`Reflection.Freedom]
  boundary env `Reflection.correction
    [`Reflection.shared_step, `Reflection.simultaneous, `Reflection.update_add]
    [`Reflection.Freedom]
  boundary env `Reflection.cycle_mate
    [`Reflection.eq34]
    [`Reflection.Lower]
  boundary env `Reflection.primitive_action
    [`Reflection.flip_basis, `Reflection.cycle_mate, `Reflection.raw_expansion, `Reflection.turn_weight, `Reflection.moved_basis]
    [`Reflection.Signed]
  boundary env `Reflection.primitive_fixed
    [`Reflection.primitive_action, `Reflection.Represents.invariant, `Reflection.jet_congr]
    [`Reflection.Freedom]
  boundary env `Reflection.projection
    [`Reflection.project, `Reflection.avg, `Reflection.three_entries, `Reflection.one_entry]
    [`Reflection.Signed]
  boundary env `Reflection.Freedom.realize
    [`Reflection.Available.add, `Reflection.Lower.add, `Reflection.jet_add, `Reflection.times_add]
    [`Reflection.Signed]
  boundary env `Reflection.coordinate_peak
    [`Reflection.correction, `Reflection.projection, `Reflection.Represents.after]
    [`Reflection.Freedom]
  boundary env `Reflection.quadratic
    [`Reflection.coordinate_peak, `Reflection.primitive_fixed, `Reflection.Freedom.realize, `Reflection.actual_change, `Reflection.actual_symmetry, `Reflection.Lower.reversed, `Reflection.raw_lower]
    [`Reflection.Residue]
  boundary env `Reflection.common_direction
    [`Reflection.generator_coeff, `Reflection.residue_polynomial, `Reflection.reduce_coeff]
    [`Reflection.Freedom]
  boundary env `Reflection.Residue.regular
    [`Reflection.Residue.opposite, `Reflection.generator_coeff, `Reflection.residue_polynomial]
    [`Reflection.Freedom]
  boundary env `Reflection.eq35
    [`Reflection.quadratic, `Reflection.projection, `Reflection.correction]
    [`Reflection.Residue]
  boundary env `Reflection.at_scale
    [`Reflection.at_power, `Reflection.eq35, `Reflection.common_direction, `Reflection.Residue.regular]
    [`Reflection.Compulsory, `Reflection.HighLaw, `Reflection.Supplied]

def projectModule (m : Name) : Bool := (`Reflection).isPrefixOf m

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
  let src ← importModules #[{module := `Reflection.Audit}] {}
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
