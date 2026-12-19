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
  boundary env `Symmetry.disproof
    [`Symmetry.original_unbounded, `Symmetry.unbounded, `Symmetry.frame_failure, `Symmetry.family_frame, `Symmetry.Failure.polynomials, `Symmetry.partition_failure, `Symmetry.exact_divisibility, `Symmetry.to_polynomial, `Symmetry.of_polynomial, `Symmetry.positives_iff, `Symmetry.equip_iff, `Symmetry.has_signs, `Biased.support, `Obstruction.maximum]
    [`Symmetry.Explicit.obstruction_at_n, `Symmetry.Explicit.means_at_n]
  boundary env `Symmetry.original_unbounded
    [`Symmetry.Failure.polynomials, `Symmetry.partition_failure, `Symmetry.frame_failure, `Symmetry.family_frame, `Obstruction.maximum]
    [`Symmetry.Explicit.layout]
  boundary env `Symmetry.counterexample
    [`Symmetry.family_frame, `Symmetry.frame_failure, `Symmetry.has_signs, `Biased.support, `Symmetry.test]
    [`Symmetry.Explicit.layout, `Symmetry.count_signs]
  boundary env `Symmetry.family
    [`Symmetry.family_frame, `Symmetry.frame_failure, `Symmetry.frame_profiles, `Symmetry.count_signs, `Symmetry.has_signs, `Symmetry.Orbit.all_profiles, `Symmetry.Orbit.equal_groups, `Symmetry.Orbit.many, `Biased.support]
    [`Symmetry.Explicit.parameters]
  boundary env `Symmetry.family_frame
    [`Symmetry.chosen_frame, `Symmetry.basic_spec, `Symmetry.Base.residue, `Symmetry.Base.all_steps, `Symmetry.mod29, `Symmetry.select_setup, `Symmetry.select_bounds, `Symmetry.select_mod, `Symmetry.mass_margin, `Symmetry.base29]
    [`Symmetry.has_signs]
  boundary env `Symmetry.frame_failure
    [`Symmetry.has_signs, `Obstruction.maximum, `Obstruction.no_reflection, `Obstruction.upper, `Obstruction.asymmetric, `Obstruction.Search.computed]
    [`Symmetry.Explicit.obstruction_at_n, `Symmetry.Orbit.many]
  boundary env `Symmetry.frame_profiles
    [`Symmetry.has_signs, `Symmetry.Orbit.many, `Symmetry.Orbit.all_profiles, `Symmetry.Orbit.equal_groups, `Symmetry.Orbit.transport, `Obstruction.read_unique, `Obstruction.candidates_card]
    [`Symmetry.Explicit.means_at_n]
  boundary env `Symmetry.has_signs
    [`Symmetry.Frame.means, `Biased.support, `Biased.strengthened, `Biased.inversion_real, `Biased.pointwise, `Biased.good, `Biased.tail, `Symmetry.Orbit.zero_iff, `Symmetry.test]
    [`Obstruction.maximum, `Symmetry.Orbit.many, `Symmetry.Explicit.means_at_n]
  boundary env `Symmetry.count_signs
    [`Symmetry.Orbit.many, `Symmetry.Orbit.per_profile, `Symmetry.Orbit.group_le, `Symmetry.Orbit.bound_count, `Biased.finite_fourier, `Symmetry.test]
    [`Symmetry.has_signs]
  boundary env `Symmetry.test
    [`Symmetry.close_frequency, `Symmetry.power_budget, `Symmetry.residual_eq, `Symmetry.nearest_bound, `Symmetry.even_phase, `Symmetry.tiny_square, `Symmetry.tiny_cubic, `Symmetry.square_bound, `Symmetry.Frame.integer]
    [`Biased.support, `Symmetry.has_signs]
  boundary env `Symmetry.even_phase
    [`Symmetry.mode, `Symmetry.Matched.pair, `Symmetry.Matched.parity, `Symmetry.Matched.on_cycle]
    [`Symmetry.box_means, `Symmetry.odd_lift]
  boundary env `Symmetry.mode
    [`Symmetry.exact_sup, `Symmetry.make_global, `Symmetry.mode_global, `Symmetry.extend_recursion, `Symmetry.collapse, `Symmetry.block_null]
    [`Symmetry.box_means, `Symmetry.odd_lift]
  boundary env `Symmetry.exact_sup
    [`Symmetry.uniform_small, `Symmetry.stride_good, `Symmetry.stride_sq, `Symmetry.sample_integral, `Symmetry.sample_reverse, `Symmetry.sample_forward, `Symmetry.vand_det, `Symmetry.vand_budget, `Symmetry.factorial_two]
    [`Symmetry.collapse]
  boundary env `Symmetry.mode_global
    [`Symmetry.degree_cut, `Symmetry.power_multiple, `Symmetry.difference29, `Symmetry.force_period, `Symmetry.lower_divisibility, `Symmetry.complement_pow, `Symmetry.vand_period]
    [`Symmetry.Explicit.period]
  boundary env `Symmetry.collapse
    [`Symmetry.E_multiple, `Symmetry.force_period, `Symmetry.split_mode]
    [`Symmetry.box_means]
  boundary env `Symmetry.Frame.integer
    [`Symmetry.odd_lift, `Symmetry.Matched.bounded, `Symmetry.lift_step, `Symmetry.profile_order, `Symmetry.adjusted_order, `Symmetry.bit_coprime, `Symmetry.dyadic_order, `Symmetry.bit_correct, `Symmetry.ramification]
    [`Symmetry.Frame.means]
  boundary env `Symmetry.Frame.means
    [`Symmetry.box_means, `Symmetry.Box.step_kills, `Symmetry.Box.cycle, `Symmetry.Box.make]
    [`Symmetry.Frame.integer]
  boundary env `Symmetry.Explicit.obstruction_at_n
    [`Symmetry.Explicit.layout, `Obstruction.upper, `Obstruction.at_bound, `Obstruction.no_reflection]
    [`Symmetry.has_signs, `Biased.support, `Symmetry.family_frame]
  boundary env `Symmetry.Explicit.means_at_n
    [`Symmetry.Explicit.layout, `Obstruction.admissible, `Symmetry.box_means]
    [`Symmetry.has_signs, `Biased.support]
  boundary env `Symmetry.Explicit.first_length
    [`Symmetry.Explicit.n, `Symmetry.Explicit.A]
    [`Symmetry.Explicit.period_spec, `Symmetry.has_signs]
  boundary env `Symmetry.FrequencyLower.frequent_failures
    [`Symmetry.FrequencyLower.many_frames, `Symmetry.FrequencyLower.round_step, `Symmetry.FrequencyLower.block_index, `Symmetry.FrequencyLower.progression, `Symmetry.FrequencyLower.valid, `Symmetry.frame_failure, `Symmetry.frame_profiles, `Symmetry.has_signs]
    [`Symmetry.Explicit.layout, `Symmetry.original_unbounded]

def projectModule (m : Name) : Bool := (`Symmetry).isPrefixOf m || (`Biased).isPrefixOf m || (`Obstruction).isPrefixOf m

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
  let src ← importModules #[{module := `Symmetry.Audit}] {}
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
