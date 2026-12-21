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
  boundary env `Shortest.Sieve.largeProof
    [`Shortest.Sieve.compute_spec]
    [`Biased.support]
  boundary env `Shortest.compulsory_eleven
    [`Shortest.top11, `Shortest.large_rest]
    [`Biased.support]
  boundary env `Shortest.third_excluded
    [`Shortest.thirty_one, `Block14.no_reflection, `Shortest.middle_reflect]
    [`Biased.support]
  boundary env `Shortest.lower_large
    [`Shortest.compulsory_eleven, `Shortest.third_excluded, `Shortest.first_excluded, `Shortest.second_excluded]
    [`Biased.support]
  boundary env `Shortest.Frequency.main_admitted
    [`Shortest.Frequency.main_input, `Shortest.Frequency.main_parity, `Shortest.Frequency.allow31]
    [`Shortest.lower_large]
  boundary env `Shortest.Frequency.critical_balance
    [`Shortest.Frequency.main_admitted, `Shortest.Frequency.Invoice.matching, `Shortest.Frequency.invoice31, `Shortest.Frequency.nearest31, `Shortest.Frequency.inside_charge31, `Shortest.Frequency.Admitted.odd]
    [`Biased.support]
  boundary env `Shortest.Frequency.large_survey
    [`Shortest.Frequency.first_limits, `Shortest.Frequency.Limits.dvd]
    [`Biased.support]
  boundary env `Shortest.Frequency.Survey.near
    [`Shortest.Frequency.characterize, `Shortest.Frequency.blade_exists, `Shortest.Frequency.off_small, `Shortest.Frequency.begin_test]
    [`Biased.support]
  boundary env `Shortest.Frequency.plain_test
    [`Shortest.Frequency.Survey.near, `Shortest.Frequency.Parity.sum, `Shortest.Frequency.phase_plain, `Shortest.Frequency.Survey.tested]
    [`Biased.support]
  boundary env `Shortest.Frequency.critical_signs
    [`Shortest.Frequency.critical_balance, `Shortest.Frequency.large_survey, `Shortest.Frequency.plain_signs, `Shortest.Frequency.plain_test, `Biased.support, `Shortest.Frequency.zero_decode]
    [`Shortest.lower_large]
  boundary env `Shortest.Frequency.shortest_counterexample
    [`Shortest.Frequency.critical_signs, `Shortest.actual, `Shortest.sufficient_exact]
    [`Shortest.sufficient]
  boundary env `Shortest.Frequency.polynomial_counterexample
    [`Shortest.Frequency.shortest_counterexample, `Shortest.lower_large, `Shortest.Failure.literal]
    [`Shortest.sufficient]
  boundary env `Shortest.Frequency.disproof
    [`Shortest.Frequency.polynomial_counterexample, `Shortest.Frequency.finite_signed, `Shortest.Frequency.finite_poly, `Shortest.Frequency.direct]
    [`Shortest.sufficient]
  boundary env `Shortest.Frequency.ordinary_minimum
    [`Shortest.Frequency.critical_signs, `Shortest.lower_large]
    [`Shortest.Frequency.shortest_counterexample]
  boundary env `Shortest.Frequency.first_minima
    [`Shortest.Frequency.critical_minima, `Shortest.Frequency.exact_triple, `Shortest.Frequency.exact_quadruple, `Shortest.Frequency.triple_cap, `Grid31.g3end, `Shortest.lower_large, `Biased.support]
    [`Shortest.Frequency.order_table]
  boundary env `Grid31.table
    [`Grid31.row6, `Grid31.row22, `Grid31.g6probed, `Grid31.survivors]
    [`Biased.support]
  boundary env `Shortest.Frequency.lines
    [`Grid31.table, `Grid31.tail]
    [`Biased.support]
  boundary env `Shortest.Frequency.by_score
    [`Shortest.Frequency.need_block, `Shortest.Frequency.feasible, `Shortest.Frequency.Design.word, `Shortest.Frequency.Design.mirror, `Biased.support]
    [`Shortest.Frequency.order_table]
  boundary env `Shortest.Frequency.free_criterion
    [`Shortest.Frequency.jump_flip, `Shortest.Frequency.need_block, `Shortest.Frequency.feasible]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.full_table
    [`Shortest.Frequency.order_table, `Shortest.Frequency.lines, `Shortest.Frequency.by_score, `Shortest.Frequency.free_criterion, `Shortest.Frequency.compulsory, `Shortest.Frequency.sparse_at, `Shortest.Frequency.first_irregular, `Shortest.Frequency.Ready.choose, `Shortest.Frequency.Ready.choose_flip, `Biased.support]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.all_profiles
    [`Shortest.Frequency.pattern_count, `Shortest.Frequency.no_more, `Shortest.Frequency.common_sign, `Shortest.Frequency.different, `Shortest.Frequency.many_profiles, `Shortest.Frequency.retain_profile, `Shortest.Frequency.Design.select]
    [`Shortest.Frequency.order_table]
  boundary env `Shortest.Frequency.doubled_minima
    [`Shortest.Frequency.order_table, `Shortest.Frequency.first_eq]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.drop_at_eleven
    [`Shortest.Frequency.peak_index, `Shortest.Frequency.by_score, `Shortest.Frequency.lines]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.two_limit
    [`Reflection.Possible.double]
    [`Biased.support]
  boundary env `Shortest.Sieve.smallProof
    [`Shortest.Sieve.compute_spec]
    [`Biased.support]
  boundary env `Shortest.Frequency.Little.smaller
    [`Shortest.Frequency.Little.high_minima, `Shortest.Frequency.Little.middle, `Shortest.Frequency.Little.low_supply, `Shortest.Frequency.Little.matched, `Shortest.Frequency.Little.rounded, `Shortest.lower_small, `Biased.support]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Actual.smaller
    [`Shortest.Frequency.Little.lengths_at, `Shortest.Frequency.Actual.exacts, `Shortest.Frequency.Actual.flexible]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Actual.doubled
    [`Shortest.Frequency.sharp_doubling, `Shortest.Frequency.resolve_fours, `Shortest.Frequency.Little.high_minima, `Reflection.Possible.double]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Actual.ratio
    [`Shortest.Frequency.Actual.larger, `Shortest.Frequency.critical_minima, `Shortest.lower_large, `Biased.support]
    [`Shortest.Frequency.Little.smaller]
  boundary env `Shortest.Frequency.lemma_six
    [`Shortest.Frequency.power_test]
    [`Biased.support]
  boundary env `Shortest.Frequency.unscaled_profiles
    [`Shortest.Frequency.RawTest.normal, `Shortest.Frequency.RawTest.from_word, `Shortest.Frequency.Design.realize, `Shortest.Frequency.Design.select, `Shortest.Frequency.Design.select_flip, `Biased.support]
    [`Shortest.Frequency.order_table]
  boundary env `Shortest.Frequency.Criteria.lemma_four
    [`Shortest.Frequency.Criteria.lemma_four_at, `Biased.support]
    [`Shortest.Frequency.Criteria.lemma_five]
  boundary env `Shortest.Frequency.Criteria.lemma_five
    [`Shortest.Frequency.Criteria.table_phase, `Shortest.Frequency.plain_phase, `Shortest.Frequency.Spectrum.finite_span]
    [`Biased.support]
  boundary env `Shortest.Frequency.Refinement.bounded_sign
    [`Shortest.Frequency.Refinement.paper_47, `Shortest.Frequency.Refinement.prepared, `Shortest.Frequency.Refinement.Trimmed.success, `Shortest.Frequency.Refinement.paper_48, `Shortest.Frequency.Refinement.factor_plate, `Shortest.Frequency.Criteria.lemma_four, `Shortest.Frequency.Criteria.table_phase, `Biased.support]
    [`Shortest.Frequency.Little.low_supply]
  boundary env `Shortest.Frequency.Refinement.charged_whole
    [`Shortest.Frequency.Refinement.whole_bounded, `Shortest.Frequency.Wide.full, `Shortest.Frequency.Refinement.charged31, `Shortest.Frequency.Refinement.AlignedSites.top, `Shortest.Frequency.Refinement.ordinary_31]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Refinement.charged_signed
    [`Shortest.Frequency.Refinement.signed_bounded, `Shortest.Frequency.Wide.reflection, `Shortest.Frequency.Refinement.mirror_bounded, `Shortest.Frequency.Refinement.charged31]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Adjustments.available
    [`Shortest.Frequency.Frame.tuned, `Shortest.Frequency.Factors.point_der, `Shortest.Frequency.reduce_one]
    [`Biased.support]
  boundary env `Shortest.Frequency.Price.paper_41
    [`Shortest.Frequency.Price.six_cells, `Shortest.Frequency.Adjustments.paper_34_63]
    [`Biased.support]
  boundary env `Shortest.Frequency.Price.paper_65
    [`Shortest.Frequency.Price.high_table, `Shortest.Frequency.Price.inner, `Shortest.Frequency.Price.first_bill, `Shortest.Frequency.Adjustments.paper_34_63]
    [`Biased.support]
  boundary env `Shortest.Frequency.Price.paper_42
    [`Shortest.Frequency.Price.exterior_small, `Shortest.Frequency.Price.exterior_sum]
    [`Biased.support]
  boundary env `Shortest.Frequency.Price.paper_66
    [`Shortest.Frequency.Price.ex_large, `Shortest.Frequency.Price.exterior_sum]
    [`Biased.support]
  boundary env `Shortest.Frequency.Poles.global_20_74
    [`Shortest.Frequency.Poles.paired_extend, `Shortest.Frequency.Poles.across_operator, `Shortest.Frequency.Poles.term_restrict]
    [`Biased.support]
  boundary env `Shortest.Frequency.Refinement.seven_signed
    [`Shortest.Frequency.Refinement.paper_71_signed, `Shortest.Frequency.Wide.reflection, `Shortest.Frequency.Wide.certificate]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Refinement.seven
    [`Shortest.Frequency.Refinement.paper_71, `Shortest.Frequency.Wide.full, `Shortest.Frequency.Wide.charge_full, `Shortest.Frequency.Wide.certificate]
    [`Shortest.Frequency.first_minima]
  boundary env `Shortest.Frequency.Poles.narrow_expansion
    [`Shortest.Frequency.Neighbor.narrow, `Shortest.Frequency.Poles.prepare, `Shortest.Frequency.Poles.coefficient, `Shortest.Frequency.Poles.top_matches, `Shortest.Frequency.Poles.paper_22_76]
    [`Biased.support]
  boundary env `Shortest.Frequency.Poles.wide_expansion
    [`Shortest.Frequency.Neighbor.wide, `Shortest.Frequency.Poles.prepare, `Shortest.Frequency.Poles.coefficient, `Shortest.Frequency.Poles.top_matches, `Shortest.Frequency.Poles.paper_22_76]
    [`Biased.support]
  boundary env `Shortest.Frequency.Wide.whole_bar
    [`Shortest.Frequency.Wide.paper_73, `Shortest.Frequency.Wide.charge_full]
    [`Shortest.Frequency.first_minima]

def privateModule (m : Name) : Bool :=
  [`Sw, `Reflection, `Block14, `Obstruction, `Symmetry, `Rays, `Biased, `Grid31].any (fun n => n.isPrefixOf m)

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
  let src ← importModules #[{module := `Sw.FinalAudit}] {}
  let mut roots := []
  let mut privateCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless privateModule m do continue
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
    privateCount := privateCount + count
  if privateCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Local proof includes {privateCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  inspectBoundaries src
  replayAll src roots
