-- Adapted from the CC0 kernel replay for Paper III. See INPUTS.md.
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

abbrev AuditM := StateT (List String) IO

def boundary (env : Environment) (key : Name) (needed denied : List Name) : AuditM Unit := do
  let proof ← collectProof env [key]
  for n in needed do
    unless proof.contains n do modify (s!"Missing {n} in {key}" :: ·)
  for n in denied do
    if proof.contains n then modify (s!"Unexpected {n} in {key}" :: ·)
  let deps := allowed.filter (fun n => proof.contains n)
  IO.println s!"Checked {key} with {proof.size} dependencies including {deps}."
  IO.println s!"  Required {needed}"
  IO.println s!"  Excluded {denied}"

def inspectBoundaries (env : Environment) : AuditM Unit := do
  boundary env `Arithmetic.finite_necessity
    [`Arithmetic.feasible_quotient, `Arithmetic.quotient_mirror, `Arithmetic.reverse_order,
     `Arithmetic.orderPoly_dvd, `Arithmetic.forced_power, `Arithmetic.large_conjugate,
     `Arithmetic.integer_product_pnat, `Arithmetic.hasse_lt, `Arithmetic.below_mult,
     `Arithmetic.cyclo_dvd_pow, `Symmetry.divisibility] []
  boundary env `Arithmetic.Success.strict_order [`Arithmetic.Parity.dvd] []
  boundary env `Arithmetic.Success.even [`Arithmetic.Parity.dvd] []

  boundary env `Arithmetic.AtLeast.required_divisor
    [`Arithmetic.required_divisor, `Arithmetic.odd_cyclo_dvd, `Arithmetic.orderPoly_dvd] []
  boundary env `Arithmetic.Box.required_divisor
    [`Arithmetic.Parity.required_divisor, `Arithmetic.odd_cyclo_dvd] []
  boundary env `Arithmetic.Feasible.representative_iff
    [`Arithmetic.classMirror_iff, `Arithmetic.Feasible.replace] []
  boundary env `Arithmetic.Box.coarsen [`Arithmetic.Feasible.reduce] []

  boundary env `Arithmetic.full_necessity
    [`Arithmetic.necessity, `Arithmetic.orders_below_cap, `Arithmetic.finite_necessity,
     `Arithmetic.no_high_cap, `Arithmetic.high_cap_divides, `Arithmetic.mass_limit,
     `WeakPNT, `Arithmetic.AtLeast.required_divisor] []
  boundary env `Arithmetic.outer_below_cap
    [`Arithmetic.no_high_cap, `WeakPNT, `Arithmetic.Box.required_divisor] []
  boundary env `Arithmetic.Fourier.hit_probability
    [`Biased.finite_fourier, `Arithmetic.Fourier.matched_phase, `Arithmetic.Fourier.prob_fixed,
     `Arithmetic.Fourier.cube_small, `Arithmetic.Fourier.square_sum] []
  boundary env `Arithmetic.Fourier.count_asymmetric
    [`Arithmetic.Fourier.count_bound, `Arithmetic.Fourier.mirror_mass,
     `Arithmetic.Fourier.mirror_half_inj, `Arithmetic.Fourier.single_le] []

  boundary env `Arithmetic.PerRequest.simultaneous
    [`Arithmetic.exceptions_eq_union,`Arithmetic.poly_le_block_pow,`Arithmetic.cap_upper] []
  boundary env `Arithmetic.holes_le
    [`Arithmetic.failed_le,`Arithmetic.ByBlock.sumThrough,`Arithmetic.prefix_le,
     `Arithmetic.decisions,`Arithmetic.CountsAt.sufficient,`Arithmetic.full_necessity,
     `Arithmetic.Decides.no_hole] []
  boundary env `Arithmetic.Success.odd_lift
    [`Arithmetic.Admissible.lift,`Arithmetic.repair_reflection,`Arithmetic.skew_split,
     `Arithmetic.Parity.rep,`Arithmetic.Room.grade,`Arithmetic.total_size] []

  boundary env `Arithmetic.counts_of_close_prepared
    [`Arithmetic.class_count, `Arithmetic.Fourier.exact_count, `Arithmetic.coord_norm,
     `Arithmetic.Fourier.mode_folded, `Arithmetic.Fourier.mode_plain,
     `Arithmetic.Fourier.hit_probability, `Arithmetic.Fourier.count_asymmetric,
     `Arithmetic.Fourier.count_all, `Arithmetic.realize_cost, `Arithmetic.Lift.readout] []

  boundary env `Arithmetic.prepared_eventually
    [`Arithmetic.Space.prepared, `Arithmetic.Success.raw, `Arithmetic.Raw.prepare,
     `Arithmetic.Success.odd_lift, `Arithmetic.Aligned.fill, `Arithmetic.Aligned.step,
     `Arithmetic.scalar_mem, `Arithmetic.scalar_first, `Arithmetic.scalar_le,
     `Arithmetic.round_step, `Arithmetic.interpolate_real, `Arithmetic.top_real,
     `Arithmetic.choose_adjacent, `Arithmetic.average_four, `Arithmetic.average_exact,
     `Arithmetic.average_match, `Arithmetic.cap_width, `Arithmetic.log_pow_width] []
  boundary env `Arithmetic.coarse_inner
    [`Arithmetic.Success.extend, `Arithmetic.Prepared.refine_class,
     `Arithmetic.Lift.admissible, `Arithmetic.margin_coarse, `Arithmetic.Space.prepared] []

  boundary env `Arithmetic.close_eventually
    [`Arithmetic.Deep.close, `Arithmetic.CloseRow.strong, `Arithmetic.CloseRow.chain,
     `Arithmetic.CloseRow.extension, `Arithmetic.CloseRow.small, `Arithmetic.collision,
     `Arithmetic.Tiny.uniform, `Arithmetic.Tiny.limited, `Arithmetic.Tiny.prolong,
     `Symmetry.prolong_kill, `Symmetry.stride_good, `Arithmetic.Chain.two_factorials,
     `Arithmetic.Chain.lower, `Arithmetic.Chain.diff_bound, `Arithmetic.trace_eq,
     `Arithmetic.Deep.rigid, `Arithmetic.Constraints.surplus, `Arithmetic.Constraints.sharp,
     `Arithmetic.Constraints.no_mixed, `Arithmetic.Constraints.pp_neighbors,
     `Arithmetic.log_cross, `Arithmetic.scalar_ratio, `Arithmetic.self_upper] []
  boundary env `Arithmetic.theorem_one
    [`Arithmetic.necessity, `Arithmetic.finite_necessity, `Arithmetic.counts_eventually,
     `Arithmetic.prepared_eventually, `Arithmetic.close_eventually,
     `Arithmetic.counts_of_close_prepared, `Arithmetic.reflection_sign,
     `Arithmetic.Witness.no_reflection, `Arithmetic.Witness.realizes, `WeakPNT] []

  boundary env `Arithmetic.Roster.interval
    [`Arithmetic.Roster.contract, `Arithmetic.Dual.raw, `Arithmetic.Spectrum.conditioning,
     `Arithmetic.Spectrum.edgeEstimate, `Margin.Readback.contracted, `Arithmetic.Roster.realizes,
     `Arithmetic.Roster.binary_period, `Arithmetic.ClassMirror.shift, `Arithmetic.Parity.shift] []
  boundary env `Arithmetic.Cut.restore
    [`Arithmetic.Cut.obstruction, `Arithmetic.Roster.glue, `Arithmetic.Lone.binary_reset,
     `Arithmetic.Lone.upper, `Arithmetic.Restored.price, `Arithmetic.Roster.dual,
     `Arithmetic.Charge.grid, `Arithmetic.Scaled.value] []
  boundary env `Arithmetic.Cut.variation
    [`Arithmetic.Cut.restore, `Arithmetic.Cut.projected, `Arithmetic.smooth_preserves,
     `Arithmetic.SmoothTest.blur_cost, `Arithmetic.blur_slack, `Arithmetic.Lone.motion,
     `Arithmetic.Lone.lower, `Arithmetic.projection_error, `Arithmetic.variation,
     `Arithmetic.truncated_lower] []
  boundary env `Arithmetic.Regime.stride_limit
    [`Arithmetic.Regime.period_limit, `Arithmetic.Regime.above_limit,
     `Arithmetic.Regime.mass_limit, `Arithmetic.baseCost_zero, `Arithmetic.lcm_log_upper,
     `Arithmetic.segment_limit, `Arithmetic.curve_lower, `Arithmetic.curve_upper, `WeakPNT] []
  boundary env `Arithmetic.proposition_two
    [`Arithmetic.Regime.group_transfer, `Arithmetic.Regime.direct, `Arithmetic.Cut.direct,
     `Arithmetic.Outer.padded, `Arithmetic.Roster.interval, `Arithmetic.Cut.variation,
     `Arithmetic.FirstMissing.padded_variation, `Arithmetic.FirstMissing.core_affordable,
     `Arithmetic.Parity.forced, `Arithmetic.Parity.required_divisor,
     `Arithmetic.Regime.blur_budget, `Arithmetic.Regime.core_limit, `Arithmetic.core_threshold,
     `Arithmetic.BlurBudget.pair, `Arithmetic.Grid.smooth_cost, `Arithmetic.Regime.stride_limit] []
  boundary env `Arithmetic.per_request
    [`Arithmetic.counter_regime, `Arithmetic.extract_regime, `Arithmetic.Regime.gap_exponent,
     `Arithmetic.Regime.forced_exponent, `Arithmetic.Regime.nonzero, `Arithmetic.Regime.extract_group,
     `Arithmetic.Regime.first_missing, `Arithmetic.largest_group, `Arithmetic.GapGroup.exponent,
     `Arithmetic.choose_exponents, `Arithmetic.GapGroup.trivial, `Arithmetic.GapGroup.spacing,
     `Arithmetic.Regime.group_transfer, `Arithmetic.group_count, `Arithmetic.FirstMissing.common_dvd,
     `Arithmetic.Regime.common_limit, `Margin.Rules.divisor_bound, `Margin.Rules.period_bound,
     `Arithmetic.Regime.direct, `Arithmetic.Cut.variation, `WeakPNT]
    [`Arithmetic.counts_eventually, `Arithmetic.theorem_one]
  boundary env `Arithmetic.theorem_two
    [`Arithmetic.per_request, `Arithmetic.PerRequest.simultaneous, `Arithmetic.block_eighth,
     `Arithmetic.through_eighth, `Arithmetic.holes_eighth, `Arithmetic.holes_le,
     `Arithmetic.counts_eventually, `Arithmetic.simultaneous_decisions, `Arithmetic.decisions,
     `Arithmetic.full_necessity, `Arithmetic.close_eventually, `Arithmetic.prepared_eventually] []

  boundary env `Arithmetic.quotient_test_iff
    [`Arithmetic.Parity.quotient_iff, `Arithmetic.Parity.degree, `Arithmetic.reduceTwo_mk,
     `Arithmetic.quotient_mirror_iff, `Arithmetic.realData_mk, `Arithmetic.Realizes.remainder_iff]
    []
  boundary env `Arithmetic.LocalFourier.lemma_one
    [`Arithmetic.LocalFourier.bit_inversion, `Arithmetic.LocalFourier.lower_mode,
     `Arithmetic.LocalFourier.total, `Arithmetic.LocalFourier.budget_lt,
     `Arithmetic.LocalFourier.gap_bound, `Biased.one_column]
    []
  boundary env `Arithmetic.Grid.resolved_close
    [`Arithmetic.Grid.resolved_span, `Arithmetic.Grid.uniform_cost, `Arithmetic.Grid.loss_small,
     `Arithmetic.Grid.constrain, `Arithmetic.Grid.twenty_one, `Arithmetic.Grid.twenty_five,
     `Arithmetic.Grid.next_degree, `Arithmetic.Harmonic.resolve,
     `Arithmetic.Harmonic.Resolution.recurrent_difference, `Arithmetic.Grid.weighted_log,
     `Arithmetic.Chain.lower, `Arithmetic.Chain.diff_bound, `Arithmetic.Grid.find_short,
     `Arithmetic.Grid.square_estimate, `Arithmetic.Constraints.surplus]
    [`Arithmetic.close_eventually]
  boundary env `Arithmetic.Legendre.correction
    [`Arithmetic.Legendre.corrected, `Arithmetic.Legendre.do_interpolate,
     `Arithmetic.Legendre.real_interpolate, `Arithmetic.Legendre.solve,
     `Arithmetic.Legendre.measure_iff, `Arithmetic.Legendre.orthonormal,
     `Arithmetic.Legendre.discrepancy_bound, `Arithmetic.Legendre.target_uniform,
     `Arithmetic.Legendre.thirty_one, `Arithmetic.Legendre.cost_small, `Arithmetic.Success.means,
     `Arithmetic.lift_round, `Arithmetic.precise_scalar, `Arithmetic.prime_associate,
     `Arithmetic.Component.twenty_six, `Arithmetic.fourier_half_change,
     `Arithmetic.preimage_round, `Arithmetic.nearest_DFT, `Arithmetic.inverseDFT_spec,
     `Arithmetic.inverseDFT_at]
    [`Arithmetic.prepared_eventually, `Arithmetic.twenty_six, `Arithmetic.repair_reflection,
     `Arithmetic.round_step]
  boundary env `Arithmetic.Grid.manuscript_one
    [`Arithmetic.necessity, `Arithmetic.finite_necessity, `Arithmetic.Grid.strict_uniform,
     `Arithmetic.Grid.count_strict, `Arithmetic.Legendre.prepared,
     `Arithmetic.Legendre.correction, `Arithmetic.Grid.resolved_close,
     `Arithmetic.Grid.full_probability, `Arithmetic.Grid.paired_probability,
     `Arithmetic.Grid.close_paired, `Arithmetic.Grid.folded_hit_iff,
     `Arithmetic.LocalFourier.lemma_one, `Arithmetic.Fourier.count_asymmetric,
     `Arithmetic.Fourier.count_all, `Arithmetic.Lift.readout, `Arithmetic.Witness.no_reflection,
     `Arithmetic.Witness.realizes, `Arithmetic.reflection_sign, `WeakPNT]
    [`Arithmetic.theorem_one, `Arithmetic.counts_eventually, `Arithmetic.prepared_eventually,
     `Arithmetic.close_eventually]
  boundary env `Arithmetic.quotient_one
    [`Arithmetic.Grid.manuscript_one, `Arithmetic.Grid.strict_uniform, `Arithmetic.accepts_mk,
     `Arithmetic.quotient_test_iff, `Arithmetic.box_classes, `Arithmetic.Witness.no_reflection,
     `Arithmetic.Witness.realizes]
    []
  boundary env `Arithmetic.manuscript_quarter
    [`Arithmetic.root_quarter, `Arithmetic.pointwise_ordinary, `Arithmetic.ordinary_count,
     `Arithmetic.forty_one, `Arithmetic.quarter_choice, `Arithmetic.PerRequest.simultaneous,
     `Arithmetic.through_le, `Arithmetic.Roster.interval]
    [`Arithmetic.theorem_two, `Arithmetic.Regime.group_transfer, `Arithmetic.Cut.variation,
     `Arithmetic.Regime.nonzero]
  boundary env `Arithmetic.ContinuousTime.restore_bound
    [`Arithmetic.ContinuousTime.from_local_profiles, `Arithmetic.ContinuousTime.choose_local,
     `Arithmetic.ContinuousTime.one_local, `Arithmetic.ContinuousTime.choose_zeros,
     `Arithmetic.ContinuousTime.glue_choices, `Arithmetic.ContinuousTime.insert_choice,
     `Arithmetic.ContinuousTime.supNorm_le, `Arithmetic.Lone.zero_component,
     `Arithmetic.Lone.fifty, `Arithmetic.Lone.ceiling, `Arithmetic.Lone.half_target,
     `Arithmetic.preimage_round, `Arithmetic.inverseDFT_at, `Arithmetic.missing_fee,
     `Arithmetic.ContinuousTime.fifty_two, `Arithmetic.ContinuousTime.Plan.all_moments,
     `Arithmetic.ContinuousTime.Plan.averaged_bound, `Arithmetic.ContinuousTime.Plan.retained,
     `Arithmetic.ContinuousTime.Plan.removed, `Arithmetic.ContinuousTime.Plan.matching,
     `Arithmetic.Legendre.repair, `Arithmetic.Restored.profile, `Residues.radius,
     `Residues.retained_real, `Residues.removed_real]
    [`Arithmetic.ContinuousTime.restore, `Arithmetic.ContinuousTime.assemble, `Arithmetic.Roster.glue,
     `Arithmetic.Lone.upper]
  boundary env `Arithmetic.ContinuousTime.active_restore
    [`Arithmetic.ContinuousTime.Instance.fifty_eight,
     `Arithmetic.ContinuousTime.Instance.project_smooth, `Arithmetic.ContinuousTime.active_gain,
     `Arithmetic.ContinuousTime.active_estimates, `Arithmetic.ContinuousTime.sixty_one,
     `Arithmetic.ContinuousTime.telescope, `Arithmetic.ContinuousTime.active_lower,
     `Arithmetic.ContinuousTime.RegularProfile.resample_upper,
     `Arithmetic.ContinuousTime.sixty_four, `Arithmetic.ContinuousTime.sixty_five,
     `Arithmetic.ContinuousTime.fifty_five, `Arithmetic.ContinuousTime.restore_bound,
     `Arithmetic.Legendre.repair]
    []
  boundary env `Arithmetic.ContinuousTime.manuscript_transfer
    [`Arithmetic.ContinuousTime.manuscript_group, `Arithmetic.ContinuousTime.make_instance,
     `Arithmetic.ContinuousTime.prime_limits, `Arithmetic.ContinuousTime.active_restore,
     `Arithmetic.ContinuousTime.fifty_four, `Arithmetic.ContinuousTime.self_adjoint,
     `Arithmetic.ContinuousTime.direct_transfer, `Arithmetic.Legendre.shorter_pad,
     `Arithmetic.Legendre.legendre_pad, `Arithmetic.Legendre.legendre_edge,
     `Margin.Readback.contracted, `Arithmetic.Parity.forced, `Arithmetic.Roster.admissible_shift,
     `Arithmetic.Roster.low, `Arithmetic.Roster.shift, `Arithmetic.ContinuousTime.sixty,
     `Arithmetic.ContinuousTime.moving_core, `Arithmetic.Regime.stride_limit, `WeakPNT,
     `Arithmetic.ContinuousTime.short_instance, `Arithmetic.ContinuousTime.PrimeLimits.smaller,
     `Arithmetic.ContinuousTime.choose_local]
    [`Arithmetic.ContinuousTime.group_transfer, `Arithmetic.Regime.group_transfer,
     `Arithmetic.proposition_two, `Arithmetic.Cut.restore, `Arithmetic.Cut.variation,
     `Arithmetic.forty_six, `Arithmetic.Spectrum.edgeEstimate, `Arithmetic.Roster.interval]
  boundary env `Arithmetic.ContinuousTime.uniform_eighth
    [`Arithmetic.counter_regime, `Arithmetic.ContinuousTime.seventy,
     `Arithmetic.ContinuousTime.sixty_nine, `Arithmetic.ContinuousTime.sixty_six,
     `Arithmetic.ContinuousTime.sixty_seven, `Arithmetic.ContinuousTime.sixty_eight,
     `Arithmetic.ContinuousTime.compare_group, `Arithmetic.ContinuousTime.manuscript_group,
     `Arithmetic.ContinuousTime.active_restore, `Arithmetic.Regime.first_missing,
     `Arithmetic.Regime.extract_group, `Arithmetic.Regime.forced_exponent,
     `Arithmetic.Comparison.limit, `Arithmetic.LimitComparison.square, `Arithmetic.group_count,
     `Arithmetic.FirstMissing.common_dvd, `Arithmetic.Regime.common_limit, `WeakPNT]
    [`Arithmetic.theorem_one, `Arithmetic.theorem_two, `Arithmetic.Grid.manuscript_one,
     `Arithmetic.Grid.strict_uniform, `Arithmetic.per_request, `Arithmetic.Regime.group_transfer,
     `Arithmetic.Cut.variation]
  boundary env `Arithmetic.ContinuousTime.manuscript_two
    [`Arithmetic.ContinuousTime.uniform_eighth, `Arithmetic.ContinuousTime.counts,
     `Arithmetic.Grid.strict_uniform, `Arithmetic.Legendre.correction,
     `Arithmetic.Grid.resolved_close, `Arithmetic.PerRequest.simultaneous, `Arithmetic.through_le,
     `Arithmetic.holes_le, `Arithmetic.decisions, `Arithmetic.full_necessity,
     `Arithmetic.Decides.no_hole]
    [`Arithmetic.theorem_two, `Arithmetic.counts_eventually, `Arithmetic.Cut.variation]
  boundary env `Arithmetic.joint_critical
    [`Arithmetic.ContinuousTime.seventy, `Arithmetic.LimitComparison.critical,
     `Arithmetic.largest_request, `Arithmetic.extract_all]
    []
  boundary env `Arithmetic.inner_check
    [`Arithmetic.testList_iff, `Arithmetic.testClass_iff, `Arithmetic.finite_classes,
     `Arithmetic.orderPoly_integer, `Arithmetic.trial_full, `Arithmetic.LP.check_iff,
     `Arithmetic.arithmetic_check, `Arithmetic.real_check]
    []
  boundary env `Arithmetic.progression_test
    [`Arithmetic.spacing_eq, `Arithmetic.Body.short_combination]
    []
  boundary env `Arithmetic.Examples.coarse_contrast
    [`Arithmetic.Examples.coarse_pass, `Arithmetic.Examples.no_seven_free]
    []
  boundary env `Arithmetic.Harmonic.Resolution.nineteen
    [`Arithmetic.Harmonic.Expanded.nineteen, `Arithmetic.Harmonic.Resolution.recurrent_difference]
    []
  boundary env `Arithmetic.Harmonic.Resolution.twenty
    [`Arithmetic.Harmonic.Expanded.twenty, `Arithmetic.Harmonic.algebraic_integer,
     `Arithmetic.Harmonic.detected]
    []
  boundary env `Arithmetic.ContinuousTime.independent_pairs
    [`Arithmetic.ContinuousTime.crt_mean, `Arithmetic.ContinuousTime.resample_mean]
    []
  boundary env `Arithmetic.fixed_certificate
    [`Arithmetic.LP.rational_iff_real, `Arithmetic.LP.certificate, `Arithmetic.real_system]
    []
  boundary env `Arithmetic.Examples.maximum_fortyEight
    [`Arithmetic.Examples.no_seven_free, `Arithmetic.Examples.order_fortyEight]
    []
  boundary env `Arithmetic.Examples.no_seven_root
    [`Arithmetic.Examples.five_shape, `Arithmetic.Examples.simple_root,
     `Arithmetic.Examples.grouped_order, `Obstruction.necessary]
    []
  boundary env `Arithmetic.Paper.one
    [`Arithmetic.quotient_one, `Arithmetic.Paper.counted, `Arithmetic.encode_injective,
     `Arithmetic.multiplicity_eq_iff, `Arithmetic.atLeast_polynomial,
     `Arithmetic.exact_polynomial, `Arithmetic.Grid.manuscript_one]
    []
  boundary env `Arithmetic.Paper.two
    [`Arithmetic.ContinuousTime.manuscript_two, `Arithmetic.Paper.cumulative_eq,
     `Arithmetic.Paper.exceptional_eq, `Arithmetic.Paper.gap_iff]
    [`Arithmetic.theorem_two]
  boundary env `Arithmetic.Paper.outside
    [`Arithmetic.ContinuousTime.manuscript_two, `Arithmetic.Decides.free_spectrum,
     `Arithmetic.Paper.decides_iff, `Arithmetic.Decides.atLeast_exact]
    []
  boundary env `Arithmetic.Paper.hole_count
    [`Arithmetic.Paper.hole_iff, `Arithmetic.Paper.maximum_exact, `Arithmetic.Paper.two]
    []
  boundary env `Arithmetic.Component.twenty_six
    [`Arithmetic.Component.Complete.lift, `Arithmetic.Component.Complete.assemble,
     `Arithmetic.Component.Complete.single, `Arithmetic.Component.one_component,
     `Arithmetic.Component.fixed_positions, `Arithmetic.Component.same_class,
     `Arithmetic.Component.invariant, `Arithmetic.Component.cyclic,
     `Arithmetic.Component.representation, `Arithmetic.Component.grade_change,
     `Arithmetic.Component.factorization, `Arithmetic.Component.Complete.product,
     `Arithmetic.Component.coprime, `Arithmetic.scalar_cross, `Arithmetic.binary_palindrome,
     `Arithmetic.parity_half, `Arithmetic.monic_dvd_twice, `Arithmetic.Parity.rep]
    [`Arithmetic.repair_reflection, `Arithmetic.Admissible.lift, `Arithmetic.twenty_six, `WeakPNT]
  boundary env `Arithmetic.Grid.twenty_one
    [`Arithmetic.Chain.lower, `Arithmetic.Chain.diff_bound]
    [`WeakPNT]
  boundary env `Arithmetic.ContinuousTime.restore
    [`Arithmetic.ContinuousTime.assemble, `Arithmetic.ContinuousTime.fifty_two,
     `Arithmetic.ContinuousTime.Plan.all_moments, `Arithmetic.ContinuousTime.Plan.averaged_bound,
     `Arithmetic.ContinuousTime.Plan.retained, `Arithmetic.ContinuousTime.Plan.removed,
     `Arithmetic.ContinuousTime.Plan.matching, `Arithmetic.Legendre.repair,
     `Arithmetic.Roster.glue, `Arithmetic.Restored.profile, `Residues.radius,
     `Residues.retained_real, `Residues.removed_real]
    [`Arithmetic.ContinuousTime.choose_local, `Arithmetic.ContinuousTime.from_local_profiles]
  boundary env `Arithmetic.ContinuousTime.asymptotic_observation
    [`Arithmetic.ContinuousTime.uniform_observation, `Arithmetic.ContinuousTime.eventually_tolerated,
     `Arithmetic.ContinuousTime.from_local_profiles, `Arithmetic.ContinuousTime.full_cost_small,
     `Arithmetic.ContinuousTime.Drop.cut, `Arithmetic.ContinuousTime.choose_zeros,
     `Arithmetic.ContinuousTime.fifty_two, `Arithmetic.Legendre.repair]
    [`Arithmetic.ContinuousTime.manuscript_transfer, `Arithmetic.ContinuousTime.choose_local,
     `Arithmetic.ContinuousTime.fifty_four, `Arithmetic.theorem_two]
  boundary env `Arithmetic.Regime.forty_three
    [`Arithmetic.Regime.mass_limit, `Arithmetic.large_product_eq, `Arithmetic.selected_iff, `WeakPNT]
    []
  boundary env `Arithmetic.Regime.end_asymptotic
    [`Arithmetic.Regime.end_limit, `Arithmetic.Regime.end_upper, `Arithmetic.primeRange_lower,
     `Arithmetic.curve_limit]
    [`WeakPNT]
  boundary env `Arithmetic.Jumps.exact_example
    [`Arithmetic.Jumps.smooth_agrees, `Arithmetic.Jumps.ends, `Arithmetic.Jumps.even_ends,
     `Arithmetic.Jumps.area, `Arithmetic.Jumps.moment, `Arithmetic.Jumps.tent_integral,
     `Arithmetic.ContinuousTime.preserve]
    [`WeakPNT]
  boundary env `Arithmetic.ContinuousTime.Drop.projected
    [`Arithmetic.ContinuousTime.RegularProfile.condition_exact,
     `Arithmetic.ContinuousTime.RegularProfile.condition_spectrum,
     `Arithmetic.ContinuousTime.spectrum_vanish, `Arithmetic.period_sum]
    []
  boundary env `Arithmetic.large_quotients
    [`Arithmetic.long_grades, `Arithmetic.Parity.quotient_degree, `Arithmetic.first_pass,
     `Arithmetic.first_order, `Arithmetic.finite_necessity]
    [`WeakPNT]
  boundary env `Arithmetic.ContinuousTime.fifty_one
    [`Arithmetic.ContinuousTime.fifty_one_uniform, `Arithmetic.ContinuousTime.power_little_o,
     `Arithmetic.Regime.stride_growth, `WeakPNT]
    []
  boundary env `Arithmetic.Legendre.legendre_edge
    [`Arithmetic.Legendre.recover_endpoint, `Arithmetic.Legendre.family_expansion,
     `Arithmetic.Legendre.single_expansion, `Arithmetic.Legendre.lower_degree,
     `Arithmetic.Legendre.pick_index, `Arithmetic.Legendre.isolate_sum,
     `Arithmetic.Legendre.synthesize_dual, `Arithmetic.Legendre.edge_coefficients,
     `Arithmetic.Legendre.edge_inner_product, `Arithmetic.Legendre.gram_small,
     `Arithmetic.Legendre.measure_synthesis, `Arithmetic.Legendre.SmallError.lower,
     `Arithmetic.Legendre.column_sup, `Arithmetic.Legendre.L_degree]
    [`Arithmetic.Spectrum.conditioning, `Arithmetic.Spectrum.probe, `WeakPNT]
  boundary env `Arithmetic.Machine.runTest_iff
    [`Arithmetic.Machine.runList_iff, `Arithmetic.Machine.classes_iff,
     `Arithmetic.Machine.candidates_eq, `Arithmetic.Machine.cyclo_spec,
     `Arithmetic.Machine.orderVec_spec, `Arithmetic.Machine.attempt_iff,
     `Arithmetic.Machine.search_iff, `Arithmetic.Machine.axis_iff, `Arithmetic.Machine.fixed_iff,
     `Arithmetic.Machine.binary_iff, `Arithmetic.Machine.single_parity,
     `Arithmetic.Machine.reflected_iff, `Arithmetic.Machine.realBox_eq,
     `Arithmetic.Machine.steps_spec, `Arithmetic.Machine.subtractTerm_lt,
     `Arithmetic.LP.check_iff, `Arithmetic.finite_classes, `Arithmetic.rational_test]
    [`WeakPNT, `Arithmetic.theorem_one, `Arithmetic.theorem_two]
  boundary env `Arithmetic.Machine.fullTest
    [`Arithmetic.Machine.runTest, `Arithmetic.Machine.fourth, `Arithmetic.Machine.allowance,
     `Arithmetic.Machine.candidates, `Arithmetic.Machine.orderVec, `Arithmetic.Machine.classes,
     `Arithmetic.Machine.digits, `Arithmetic.Machine.scan, `Arithmetic.Machine.axis,
     `Arithmetic.Machine.search, `Arithmetic.Machine.attempt, `Arithmetic.Machine.fixed,
     `Arithmetic.Machine.realBox, `Arithmetic.Machine.admissible, `Arithmetic.Machine.binary,
     `Arithmetic.Machine.reflected, `Arithmetic.Machine.remVec, `Arithmetic.Machine.steps,
     `Arithmetic.Machine.cancel, `Arithmetic.LP.system, `Arithmetic.LP.check]
    [`Arithmetic.searchClasses, `Arithmetic.testList, `Arithmetic.fullCheck, `WeakPNT]
  boundary env `Arithmetic.Machine.sound
    [`Arithmetic.Machine.yes_iff, `Arithmetic.Machine.no_iff, `Arithmetic.Machine.fullTest_iff,
     `Arithmetic.Machine.classes_iff, `Arithmetic.Paper.one]
    [`Arithmetic.Paper.two]
  boundary env `Arithmetic.Machine.flagged_count
    [`Arithmetic.Machine.flaggedThrough_eq, `Arithmetic.Machine.flaggedBlock_eq,
     `Arithmetic.Machine.flagged_iff, `Arithmetic.Machine.unknown_iff,
     `Arithmetic.Machine.fullTest_iff, `Arithmetic.Machine.classes_iff, `Arithmetic.Paper.two]
    [`Arithmetic.Machine.sound]
  boundary env `Arithmetic.Paper.contrast_density
    [`Arithmetic.Paper.contrast_nat, `Arithmetic.Paper.contrast_of_failure,
     `Symmetry.FrequencyLower.frequent_failures]
    [`Arithmetic.Paper.one, `Arithmetic.Paper.two]
  boundary env `Arithmetic.Paper.settled_density
    [`Arithmetic.Paper.contrast_density, `Arithmetic.Paper.contrast_cover,
     `Arithmetic.Paper.loss_budget, `Arithmetic.Paper.two, `Arithmetic.Machine.simultaneous,
     `Symmetry.FrequencyLower.frequent_failures]
    []
  boundary env `Arithmetic.saturated_iff
    [`Arithmetic.Box.saturated, `Arithmetic.Feasible.saturated, `Arithmetic.odd_unit,
     `Arithmetic.exact_representative, `Arithmetic.Parity.exact_word,
     `Arithmetic.Machine.single_parity, `Arithmetic.ClassMirror.dvd_diff,
     `Arithmetic.Realizes.exact_data, `Arithmetic.finite_necessity]
    [`WeakPNT, `Arithmetic.Paper.one]
  boundary env `Arithmetic.Machine.screen_eq
    [`Arithmetic.Machine.high_no_inner, `Arithmetic.Machine.fullRows_eq,
     `Arithmetic.Machine.rowNumber_eq, `Arithmetic.Machine.possible_of_box,
     `Arithmetic.Machine.dyadic, `Arithmetic.Machine.one_outer, `Arithmetic.Box.saturated,
     `Arithmetic.Machine.fullTest_iff]
    [`WeakPNT, `Arithmetic.Paper.one]
  boundary env `Arithmetic.Machine.checkLength_eq
    [`Arithmetic.Machine.decideRequest_eq, `Arithmetic.Machine.screen_eq,
     `Arithmetic.Machine.flagged_exact, `Arithmetic.Machine.unknown_iff]
    [`WeakPNT, `Arithmetic.Paper.one]

def privateModule (m : Name) : Bool :=
  [`Arithmetic, `Audit, `Symmetry, `Biased, `Obstruction, `Margin, `Residues,
    `PrimeNumberTheoremAnd].any (fun base => base.isPrefixOf m)

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Export one bounded batch. Keep this loop separate from the outer one
to bound the Lean interpreter stack even on very large dependency graphs. -/
@[noinline] def writeRows (src : Environment) (ids : Std.HashMap Name Nat)
    (f : IO.FS.Handle) (rows : List (Name × ConstantInfo)) : IO Unit := do
  for (n, ci) in rows do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No source for {n}")
    let extra := match ci with
      | .inductInfo value => value.all ++ value.ctors
      | .ctorInfo value => [value.induct]
      | _ => []
    let mut refs := ""
    for dep in extra ++ ci.getUsedConstantsAsSet.toList do
      let some j := ids[dep]? | throw (IO.userError s!"Untracked dependency {dep} of {n}")
      refs := refs ++ " " ++ toString j
    let name := Json.compress (toJson n.toString)
    let owner := src.header.moduleNames[i]!
    f.putStrLn s!"{ids[n]!}\t{name}\t{owner}\t{kindOf ci}\t{refs.trim}"

/-- Export the checked closure for an independent per-declaration dependency
calculation. This also records the extra edges for inductive families. -/
def writeTrace (src : Environment) (cs : Batch) (path : String) : IO Unit := do
  let rows := cs.toList
  let mut ids : Std.HashMap Name Nat := {}
  for (n, _) in rows do ids := ids.insert n ids.size
  IO.FS.withFile path .write fun f => do
    f.putStrLn "id\tname\tmodule\tkind\tdependencies"
    let mut pending := rows
    while !pending.isEmpty do
      writeRows src ids f (pending.take 256)
      pending := pending.drop 256
  IO.println s!"Wrote the {cs.size}-node kernel dependency graph to {path}."

def replayAll (src : Environment) (roots : List Name) (graph : String) : IO Unit := do
  let cs ← collectProof src roots
  let init ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some expected := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Standard dependency not found {n}")
    unless (used matches .axiomInfo _) && expected.type == used.type &&
        expected.levelParams == used.levelParams do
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
    unless checked.value? true == ci.value? true && kindOf checked == kindOf ci do
      throw (IO.userError s!"Changed declaration body or kind after replay {n}")
  IO.println s!"Kernel accepted {total} entries in {batches} batches. Verified {cs.size} types, bodies and kinds."
  writeTrace src cs graph

/-- Resolve all indexed keys in the actual import graph and check each source location. -/
def checkIndex (src : Environment) (path : String) : IO Unit := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let mut seen : Std.HashSet Name := {}
  let mut refs := 0
  for line in lines.drop 1 do
    if line.isEmpty then continue
    let [decl, owner, kind, _, cites] := line.splitOn "\t" |
      throw (IO.userError s!"Malformed source index row {line}")
    let n := decl.toName
    if seen.contains n then throw (IO.userError s!"Repeated indexed name {n}")
    seen := seen.insert n
    if cites != "-" then refs := refs + 1
    let some ci := src.find? n | throw (IO.userError s!"Missing indexed name {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked indexed name {n}")
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for indexed {n}")
    let actual := src.header.moduleNames[i]!
    unless actual == owner.toName do
      throw (IO.userError s!"Wrong module for {n} expected {owner}, found {actual}")
    if kind == "lemma" || kind == "theorem" then
      unless ci matches .thmInfo _ do throw (IO.userError s!"Indexed theorem expected {n}")
  if seen.isEmpty || refs == 0 then throw (IO.userError "Empty source index")
  IO.println s!"Checked {seen.size} indexed declarations, {refs} distinct V1 references."

def main (args : List String) : IO Unit := do
  let [mode, manifest, index, graph] := args | throw (IO.userError "Expected mode, module list, source index and graph path")
  unless mode = "replay" || mode = "inspect" || mode = "locate" do
    throw (IO.userError "Unknown mode")
  let expected := ((← IO.FS.readFile manifest).splitOn "\n").filter (!·.isEmpty)
  let mut modules := []
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Audit}] {}
  let mut roots := []
  let mut rootNames : Std.HashSet Name := {}
  let mut privateCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless privateModule m do continue
    modules := m.toString :: modules
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      -- Modules can generate a second copy of the same equation theorem.
      -- Every occurrence must have exactly the type and body being replayed.
      let some actual := src.find? ci.name | throw (IO.userError s!"Missing root {ci.name}")
      unless ci.type == actual.type && ci.levelParams == actual.levelParams &&
          ci.value? true == actual.value? true && kindOf ci == kindOf actual do
        throw (IO.userError s!"Different root declaration {ci.name} in {m}")
      if rootNames.contains ci.name then
        IO.println s!"Matched duplicate root {ci.name} in {m}."
      rootNames := rootNames.insert ci.name
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    pmods := pmods + 1
    privateCount := privateCount + count
  if privateCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Local proof includes {privateCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  IO.println s!"Matched {roots.length} root occurrences to {rootNames.size} distinct names."
  unless expected.mergeSort = modules.mergeSort do
    let extra := modules.filter (!expected.contains ·)
    let missing := expected.filter (!modules.contains ·)
    throw (IO.userError s!"Module inventory mismatch: extra {extra}, missing {missing}")
  IO.println s!"Imported project and support modules match the source inventory."
  checkIndex src index
  if mode = "locate" then
    IO.println "Index only. No proof boundary check or kernel replay requested."
    return
  let (_,problems) ← (inspectBoundaries src).run []
  unless problems.isEmpty do
    for p in problems.reverse do IO.println p
    throw (IO.userError "A proof boundary failed")
  IO.println "All proof boundaries agree."
  if mode = "replay" then replayAll src roots graph
  else IO.println "Inspection only. No kernel replay requested."
