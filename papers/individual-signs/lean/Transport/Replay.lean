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
  boundary env `Transport.alternation
    [`Transport.distinct_sum, `Transport.repeated_slot, `Transport.same_monomial, `Transport.parity_swap]
    [`Transport.eq10, `Transport.displacement]
  boundary env `Transport.mixed_cancel
    [`Transport.alternation, `Transport.expand_one, `Transport.raised_sum, `Transport.raised_product]
    [`Transport.eq13]
  boundary env `Transport.eq10
    [`Transport.mixed_cancel, `Transport.monomial, `Transport.parity]
    [`Transport.eq12, `Transport.eq13, `Transport.Fits]
  boundary env `Transport.raw_cancel
    [`Transport.indices, `Transport.eq10]
    [`Transport.Fits]
  boundary env `Transport.reading_cancel
    [`Transport.eq10, `Transport.IsReading]
    [`Transport.eq12]
  boundary env `Transport.eq12
    [`Transport.displacement, `Transport.indices]
    [`Transport.eq10, `Transport.Fits]
  boundary env `Transport.displacement_pos
    [`Transport.displacement_bounds, `Transport.displacement_zero]
    [`Transport.eq10, `Transport.Fits]
  boundary env `Transport.shifted_reading
    [`Transport.displacement_reading, `Transport.eq12, `Transport.slot_reading, `Transport.scale_reading, `Transport.sub_reading]
    [`Transport.eq10]
  boundary env `Transport.radix_reading
    [`Transport.add_reading, `Transport.sum_reading, `Transport.scale_reading]
    [`Transport.Fits]
  boundary env `Transport.eq13
    [`Transport.moved_sum, `Transport.omit_identity, `Transport.parity_id, `Transport.eq10]
    [`Transport.eq12, `Transport.Fits]
  boundary env `Transport.one_copy
    [`Transport.eq13, `Transport.change]
    [`Transport.Layout, `Transport.after]
  boundary env `Transport.recover
    [`Transport.count_exact]
    [`Transport.eq10, `Transport.Fits]
  boundary env `Transport.has_orientation
    [`Transport.default_positive, `Transport.set_orientation, `Transport.sign_square, `Transport.odd_sign]
    [`Transport.eq10, `Transport.eq13]
  boundary env `Transport.orientation_iff
    [`Transport.has_orientation, `Transport.orientation_forced]
    [`Transport.transfer]
  boundary env `Transport.charged
    [`Transport.at_hit, `Transport.untouched, `Transport.disjoint_hits, `Transport.Oriented]
    [`Transport.eq10, `Transport.recover]
  boundary env `Transport.per_source
    [`Transport.one_copy, `Transport.eq13, `Transport.recover]
    [`Transport.has_orientation]
  boundary env `Transport.transfer
    [`Transport.per_source, `Transport.good_zero, `Transport.charged, `Transport.orbit_zero, `Transport.after, `Transport.signs, `Transport.eq10, `Transport.eq13]
    [`Transport.eq12, `Transport.has_orientation, `Transport.Indexing]
  boundary env `Transport.simultaneous
    [`Transport.transfer, `Transport.has_orientation, `Transport.signs_unit, `Transport.orientation_iff]
    [`Transport.Indexing, `Transport.template_exact]
  boundary env `Transport.word_transfer
    [`Transport.simultaneous, `Transport.reindexed, `Transport.word_at, `Transport.source_sign, `Transport.flip_sign, `Transport.keep_sign, `Transport.Indexing]
    [`Transport.CopiesOf, `Transport.eq12]
  boundary env `Transport.first_plus
    [`Transport.word_at, `Transport.source_sign, `Transport.CopiesOf]
    [`Transport.eq10, `Transport.transfer]
  boundary env `Transport.template_moments
    [`Transport.reindexed, `Transport.simultaneous, `Transport.CopiesOf]
    [`Transport.translated]
  boundary env `Transport.through_leading
    [`Transport.template_moments, `Transport.first_translated, `Transport.translated]
    [`Transport.first_plus]
  boundary env `Transport.template_exact
    [`Transport.through_leading, `Transport.word, `Transport.transfer, `Transport.eq10, `Transport.eq13]
    [`Transport.first_plus, `Transport.eq12]

def projectModule (m : Name) : Bool := (`Transport).isPrefixOf m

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
  let src ← importModules #[{module := `Transport.Audit}] {}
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
