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
  let errors ← IO.mkRef (0 : Nat)
  let boundary (e : Environment) (key : Name) (required denied : List Name) : IO Unit := do
    try
      for n in required ++ denied do
        unless e.contains n do throw (IO.userError s!"Invalid dependency name {n} in {key}")
      boundary e key required denied
    catch err =>
      errors.modify (· + 1)
      IO.println s!"Dependency test {key} failed. {err}"
  boundary env `SignReserve.Signed.gcd
    [`SignReserve.Signed.certificate, `SignReserve.Signed.finish, `SignReserve.GcdOf.unique]
    [`SignReserve.GcdOf.all]
  boundary env `SignReserve.GcdOf.all
    [`SignReserve.GcdOf.root, `SignReserve.power_order, `SignReserve.expand_mult, `SignReserve.GcdOf.all_closed]
    [`SignReserve.GcdOf.invert]
  boundary env `SignReserve.GcdOf.invert
    [`SignReserve.GcdOf.root, `SignReserve.GcdOf.stable, `SignReserve.GcdOf.bezout, `SignReserve.expand_mult]
    [`SignReserve.grid_kernel]
  boundary env `SignReserve.grid_kernel
    [`SignReserve.GcdOf.invert, `SignReserve.GcdOf.stable, `SignReserve.comb_zero, `SignReserve.drop_shift]
    [`SignReserve.coefficients]
  boundary env `SignReserve.grid_round
    [`SignReserve.grid_kernel, `SignReserve.window_round, `SignReserve.fitted]
    [`SignReserve.coefficients]
  boundary env `SignReserve.coefficients
    [`SignReserve.Spanner.light, `SignReserve.tracks, `SignReserve.pay_window, `SignReserve.step, `SignReserve.terminal, `SignReserve.telescope, `SignReserve.grid_round]
    [`SignReserve.fixed_basis, `SignReserve.reserve]
  boundary env `SignReserve.reserve_for
    [`SignReserve.placement, `SignReserve.site_lt, `SignReserve.slot_cost, `SignReserve.digit_row, `SignReserve.coefficients]
    [`SignReserve.fixed_basis, `SignReserve.swapLoop]
  boundary env `SignReserve.reserve
    [`SignReserve.fixed_basis, `SignReserve.reserve_for]
    [`SignReserve.chooseBasis]
  boundary env `SignReserve.single_mean
    [`SignReserve.choice_count, `SignReserve.choice_hits, `SignReserve.copy_signs]
    [`SignReserve.reserve]
  boundary env `SignReserve.exterior_of_full
    [`SignReserve.single_mean, `SignReserve.charges, `SignReserve.transfer]
    [`SignReserve.Universal]
  boundary env `SignReserve.Universal.vertex
    [`SignReserve.Universal.integral, `SignReserve.Universal.correct, `SignReserve.Extreme.sparse, `SignReserve.tied_light]
    [`SignReserve.Box.sparse]
  boundary env `SignReserve.theorem_one
    [`SignReserve.Signed.gcd, `SignReserve.simultaneous, `SignReserve.erasures, `SignReserve.reserve, `SignReserve.exterior_of_full, `SignReserve.Universal.after_rounding, `SignReserve.reduce]
    [`SignReserve.ExactDet, `SignReserve.ExactQuery, `SignReserve.solve, `SignReserve.run]
  boundary env `SignReserve.coordinate_statement
    [`SignReserve.Signed.gcd, `SignReserve.simultaneous, `SignReserve.GcdOf.rank, `SignReserve.coefficients, `SignReserve.exterior_of_full, `SignReserve.box_coordinates, `SignReserve.Universal.after_rounding]
    [`SignReserve.theorem_one, `SignReserve.ExactQuery, `SignReserve.corrector]
  boundary env `SignReserve.neither
    [`SignReserve.erasures, `SignReserve.Works.full]
    [`SignReserve.ordinary, `SignReserve.corrector]
  boundary env `SignReserve.search
    [`SignReserve.swapLoop_ok, `SignReserve.first_volume, `SignReserve.volume_bound, `SignReserve.entry_bound, `SignReserve.GcdOf.height, `SignReserve.interpolate]
    [`SignReserve.fixed_basis]
  boundary env `SignReserve.makeLayout_works
    [`SignReserve.prepared_works, `SignReserve.prepare_ok, `SignReserve.install_spec, `SignReserve.tickets_cost, `SignReserve.search, `SignReserve.coefficients]
    [`SignReserve.fixed_basis, `SignReserve.solve]
  boundary env `SignReserve.emit_code
    [`SignReserve.code_ok, `SignReserve.ships, `SignReserve.baseline_value, `SignReserve.first_block, `SignReserve.stencil_span, `SignReserve.Scale.buffer, `SignReserve.ticket_sum]
    [`SignReserve.fixed_basis]
  boundary env `SignReserve.run_ok
    [`SignReserve.applyLayout_ok, `SignReserve.emit_code, `SignReserve.Universal.outer_step, `SignReserve.chosen_spanner, `SignReserve.ready_ok]
    [`SignReserve.refQuery]
  boundary env `SignReserve.small_point
    [`SignReserve.freeze, `SignReserve.fewer, `SignReserve.system_short, `SignReserve.square_short, `SignReserve.gram_independent]
    [`SignReserve.solve]
  boundary env `SignReserve.finite_algorithm
    [`SignReserve.primitives, `SignReserve.small_point, `SignReserve.certified, `SignReserve.run_ok, `SignReserve.inner_queries, `SignReserve.track_bits]
    [`SignReserve.theorem_one, `SignReserve.refQuery]
  boundary env `SignReserve.solve_spec
    [`SignReserve.select_maximal, `SignReserve.take_spec, `SignReserve.MaxPins.rank, `SignReserve.MaxPins.short, `SignReserve.recover_exact, `SignReserve.gram_independent]
    [`SignReserve.refQuery]
  boundary env `SignReserve.Budget.recovery
    [`SignReserve.innerZ_bound, `SignReserve.int_minor_bound, `SignReserve.pinRows, `SignReserve.pinRhs]
    [`SignReserve.select_maximal]
  boundary env `SignReserve.reduction
    [`SignReserve.certified, `SignReserve.outer_exact, `SignReserve.inner_exact, `SignReserve.solve_spec, `SignReserve.query_count, `SignReserve.outside_budget, `SignReserve.QuerySize.inside_budget]
    [`SignReserve.refQuery]
  boundary env `SignReserve.discover_exact
    [`SignReserve.design_lower, `SignReserve.design_value, `SignReserve.annihilates, `SignReserve.monic_possible, `SignReserve.stencil_span]
    [`SignReserve.low_exact]
  boundary env `SignReserve.low_exact
    [`SignReserve.solve_spec, `SignReserve.design_low, `SignReserve.recurrence, `SignReserve.basis_start]
    [`SignReserve.discover_exact]
  boundary env `SignReserve.columns_exact
    [`SignReserve.table_column, `SignReserve.recurrence, `SignReserve.init_col]
    [`SignReserve.recoverLow]
  boundary env `SignReserve.corrector
    [`SignReserve.firstPrime_spec, `SignReserve.discover_exact, `SignReserve.low_exact, `SignReserve.columns_exact, `SignReserve.reduction, `SignReserve.construct_eq, `SignReserve.sites_eq]
    [`SignReserve.refQuery, `SignReserve.fixed_basis]
  boundary env `SignReserve.word_correct
    [`SignReserve.corrector, `SignReserve.construct_eq, `SignReserve.certified, `SignReserve.word]
    [`SignReserve.refQuery]
  boundary env `SignReserve.refQuery_exact
    [`SignReserve.freeze, `SignReserve.refDet_exact, `SignReserve.testPoint_exact, `SignReserve.recover_exact]
    [`SignReserve.unique_query]
  boundary env `SignReserve.from_data
    [`SignReserve.Signed.gcd, `SignReserve.word_correct, `SignReserve.corrector, `SignReserve.refQuery_exact, `SignReserve.refDet_exact]
    [`SignReserve.theorem_one, `SignReserve.fixed_basis]
  boundary env `SignReserve.substitutes
    [`SignReserve.same_word, `SignReserve.unique_query, `SignReserve.unique_det, `SignReserve.refQuery_exact]
    [`SignReserve.from_data]
  boundary env `SignReserve.patch_exact
    [`SignReserve.emit_code, `SignReserve.sites_eq, `SignReserve.inner_exact, `SignReserve.firstPrime_spec]
    [`SignReserve.outer_exact]
  boundary env `SignReserve.patch_keep
    [`SignReserve.patch_exact, `SignReserve.corrector, `SignReserve.fill_ok]
    [`SignReserve.ordinary]
  boundary env `SignReserve.full_schedule
    [`SignReserve.corrector, `SignReserve.reduction, `SignReserve.query_count, `SignReserve.first_limits, `SignReserve.design_budget]
    [`SignReserve.refQuery]
  boundary env `SignReserve.count_test
    [`SignReserve.count_inputs, `SignReserve.count_column]
    [`SignReserve.ordinary]
  boundary env `SignReserve.exterior_boundary
    [`SignReserve.count_pair, `SignReserve.ordinary, `SignReserve.neither, `SignReserve.all_plus_fails]
    [`SignReserve.from_data]

  boundary env `LocalXII.integral_step
    [`LocalXII.generator_cost, `XII.row_scalar]
    [`LocalXII.extend]
  boundary env `LocalXII.extend
    [`LocalXII.integral_step, `LocalXII.Jump, `LocalXII.smooth_spec]
    [`LocalXII.blocks_correct]
  boundary env `LocalXII.piece_correct
    [`LocalXII.block_fit, `SignReserve.corrector, `SignReserve.refDet_exact, `SignReserve.refQuery_exact]
    [`LocalXII.extend]
  boundary env `LocalXII.blocks_correct
    [`LocalXII.piece_correct]
    [`LocalXII.extend]
  boundary env `LocalXII.two_queries
    [`LocalXII.answer, `LocalXII.blocks]
    [`LocalXII.blocks_correct]
  boundary env `LocalXII.round_explicit
    [`LocalXII.extend, `LocalXII.blocks_correct, `LocalXII.exact_at_target]
    [`LocalXII.sizes_exist]
  boundary env `LocalXII.theorem_four
    [`LocalXII.round_explicit, `LocalXII.poly_rows, `LocalXII.sizes_exist]
    [`LocalXII.theorem_four_full]
  boundary env `LocalXII.theorem_four_full
    [`LocalXII.theorem_four, `SignReserve.Signed.gcd, `LocalXII.decreasing_retained]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.necessary
    [`LocalXII.Spec.dyad_force, `LocalXII.Spec.odd_force, `Arithmetic.large_conjugate]
    [`LocalXII.Spec.initial]
  boundary env `LocalXII.Spec.initial
    [`LocalXII.Spec.binary_target, `Arithmetic.binary_palindrome]
    [`LocalXII.Spec.necessary]
  boundary env `LocalXII.Spec.first_stage
    [`LocalXII.Spec.initial, `LocalXII.extend, `LocalXII.Spec.shield_size]
    [`LocalXII.blocks_correct]
  boundary env `LocalXII.Spec.first_price
    [`LocalXII.Spec.cost_prime, `LocalXII.Spec.cost_other, `LocalXII.Spec.two_neighbors]
    [`LocalXII.Spec.second_price]
  boundary env `LocalXII.Spec.second_price
    [`LocalXII.Spec.cross_flat, `LocalXII.Spec.absorb]
    [`LocalXII.Spec.first_price]
  boundary env `LocalXII.Spec.second_stage
    [`LocalXII.theorem_four, `LocalXII.Spec.survive, `LocalXII.Spec.second_price]
    [`LocalXII.Spec.first_price]
  boundary env `LocalXII.Spec.finite_signs
    [`LocalXII.Spec.survive, `LocalXII.round_explicit, `LocalXII.Spec.first_stage]
    [`LocalXII.Spec.first_price, `LocalXII.Spec.second_price, `LocalXII.Spec.inflate]
  boundary env `LocalXII.Spec.inflate
    [`LocalXII.Spec.central_bound, `LocalXII.Spec.pp_through]
    [`LocalXII.extend]
  boundary env `LocalXII.Spec.theorem_five
    [`LocalXII.Spec.inflate, `LocalXII.Spec.scaled, `LocalXII.Spec.first_price, `LocalXII.Spec.second_stage, `LocalXII.Spec.Relation.normal, `SignReserve.corrector, `XII.row_scalar]
    [`LocalXII.Spec.necessary, `XII.cheb_exists]
  boundary env `LocalXII.Spec.both
    [`LocalXII.Spec.theorem_five]
    [`LocalXII.Spec.necessary]
  boundary env `LocalXII.Demo.Tracks.long_check
    [`LocalXII.Demo.Modular.rank_test, `LocalXII.Demo.Tracks.all_trials, `LocalXII.Demo.Tracks.visit_ok, `LocalXII.Demo.Tracks.forty_eight]
    [`LocalXII.theorem_four]
  boundary env `LocalXII.Demo.Tracks.all_trials
    [`LocalXII.Demo.Tracks.completes, `LocalXII.Demo.Tracks.forty_eight]
    [`LocalXII.Demo.Modular.rank_test]
  boundary env `LocalXII.Demo.example_exact
    [`LocalXII.Demo.no_extra]
    [`LocalXII.Demo.Tracks.long_check]
  boundary env `LocalXII.reserve_bound
    [`LocalXII.high_power]
    [`SignReserve.corrector]
  boundary env `LocalXII.Spec.first_harmonic
    [`LocalXII.Spec.power_sum, `LocalXII.Spec.at_one_price]
    [`LocalXII.Spec.first_price]
  boundary env `LocalXII.Spec.log_guard
    [`LocalXII.Spec.inflate]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.advice_for_all
    [`LocalXII.Spec.collision_bins, `LocalXII.Spec.inflate]
    [`LocalXII.Spec.vandermonde]
  boundary env `LocalXII.Spec.without_advice
    [`LocalXII.Spec.uniform_input, `LocalXII.Spec.rank_size, `LocalXII.Spec.scaled]
    [`LocalXII.Spec.advice_for_all]
  boundary env `LocalXII.Spec.fixed_max
    [`LocalXII.Spec.missing_score]
    [`LocalXII.Spec.fixed_lower, `LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.fixed_lower
    [`LocalXII.Spec.fixed_max, `LocalXII.Spec.fixed_missing, `LocalXII.Spec.missB]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.progression_ceiling
    [`LocalXII.Spec.necessary]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.progression
    [`LocalXII.Spec.without_advice]
    [`LocalXII.Spec.advice_for_all]
  boundary env `LocalXII.Spec.one_more
    [`LocalXII.Spec.Relation]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Spec.readB_eq
    [`LocalXII.Spec.lastCut_eq, `LocalXII.Spec.lastRoot_eq]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Direct.computed
    [`LocalXII.Direct.hand_spec, `LocalXII.Spec.stated, `LocalXII.Spec.zero_correct]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Inner.constructive
    [`LocalXII.Inner.measured_pass, `LocalXII.Inner.one_string, `LocalXII.Inner.preserves, `XII.cheb_exists]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Full.batch_output
    [`LocalXII.Full.full_output, `LocalXII.Full.batch_cap]
    [`LocalXII.Inner.constructive]
  boundary env `LocalXII.Resources.one_bound
    [`LocalXII.Direct.output, `LocalXII.Resources.single_uniform, `LocalXII.Cost.query_budget]
    [`LocalXII.Full.batch_output]
  boundary env `LocalXII.Resources.two_bound
    [`LocalXII.Resources.pair_scaled, `LocalXII.Cost.operate_budget]
    [`LocalXII.Inner.constructive]
  boundary env `LocalXII.Resources.advice_cost
    [`LocalXII.Resources.pair_scaled, `LocalXII.Spec.collision_bins]
    [`LocalXII.Resources.uniform_cost]
  boundary env `LocalXII.Resources.uniform_cost
    [`LocalXII.Resources.pair_scaled, `LocalXII.Spec.uniform_input]
    [`LocalXII.Resources.advice_cost]
  boundary env `LocalXII.Resources.direct_uniform
    [`LocalXII.Spec.Decoder.build_eq, `LocalXII.Resources.generated_bound]
    [`LocalXII.Resources.advice_cost]
  boundary env `LocalXII.Resources.generated_slow
    [`LocalXII.Resources.generated_bound]
    [`LocalXII.Resources.advice_cost]
  boundary env `LocalXII.Resources.generated_progression
    [`LocalXII.Resources.generated_bound]
    [`LocalXII.Resources.advice_cost]
  boundary env `LocalXII.Spec.Decoder.build_eq
    [`LocalXII.Spec.Decoder.rankSearch_eq, `LocalXII.Spec.Decoder.table_eq, `LocalXII.Spec.Decoder.signed_code]
    [`LocalXII.Spec.collision_bins]
  boundary env `LocalXII.Reader.calculate_eq
    [`LocalXII.Reader.emit_eq, `LocalXII.Reader.stored_gap, `LocalXII.Reader.prefixAt_eq, `LocalXII.Circuit.costed, `LocalXII.Direct.read_target]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Reader.entries_eq
    [`LocalXII.Reader.calculate_eq, `LocalXII.Reader.liftAt_eq]
    [`LocalXII.Direct.issue_spec]
  boundary env `LocalXII.Reader.partD
    [`LocalXII.Reader.site_eq, `LocalXII.Reader.entries_eq, `LocalXII.Reader.visit_eq, `LocalXII.Direct.compute_eq, `LocalXII.Backend.call_eq]
    [`LocalXII.Spec.theorem_five]
  boundary env `LocalXII.Reader.rational_site
    [`LocalXII.Resources.one_bound, `LocalXII.Reader.run_eq, `LocalXII.Reader.den_size, `LocalXII.Reader.calculate_eq]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Reader.three
    [`LocalXII.Reader.run]
    [`LocalXII.Reader.partD]
  boundary env `LocalXII.Reader.rejected
    [`LocalXII.Spec.necessary, `LocalXII.Spec.lastTwo_eq]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Reader.partE
    [`LocalXII.Resources.two_bound, `LocalXII.Reader.accept, `LocalXII.Reader.given_eq, `LocalXII.Reader.for_next, `LocalXII.Reader.initial_eq, `LocalXII.Reader.entries_eq, `LocalXII.Direct.compute_eq]
    [`LocalXII.Spec.theorem_five, `LocalXII.Inner.constructive, `LocalXII.Reader.partD_inner, `XII.cheb_exists]
  boundary env `LocalXII.Reader.perOrder
    [`LocalXII.Resources.advice_cost, `LocalXII.Reader.enough, `LocalXII.Spec.collision_bins]
    [`LocalXII.Reader.uniform]
  boundary env `LocalXII.Reader.uniform
    [`LocalXII.Resources.direct_uniform, `LocalXII.Reader.enough, `LocalXII.Spec.Decoder.build_eq]
    [`LocalXII.Reader.perOrder, `XII.cheb_exists]
  boundary env `LocalXII.Reader.partD_inner
    [`LocalXII.Inner.constructive, `LocalXII.Reader.make_eq, `LocalXII.Reader.fill_eq, `SignReserve.unique_query]
    [`LocalXII.Spec.theorem_five, `LocalXII.Reader.partE]
  boundary env `LocalXII.Sampling.tight_grid
    [`LocalXII.Sampling.product_cost, `LocalXII.Sampling.overlap, `SignReserve.fitted, `SignReserve.grid_kernel]
    [`SignReserve.grid_round]
  boundary env `LocalXII.Sampling.column_expansion
    [`LocalXII.Sampling.from_pairs, `Arithmetic.pair_dvd, `LocalXII.Sampling.linear_at]
    [`LocalXII.Sampling.represent]
  boundary env `LocalXII.Sampling.represent
    [`LocalXII.Sampling.column_expansion, `LocalXII.Sampling.from_dual, `LocalXII.Sampling.difference, `LocalXII.Sampling.isolate]
    [`SignReserve.tracks]
  boundary env `LocalXII.Sampling.unshifted
    [`LocalXII.Sampling.compressed, `LocalXII.Sampling.tight_grid, `LocalXII.Sampling.adjacent, `LocalXII.Sampling.terminal, `LocalXII.Sampling.telescope]
    [`SignReserve.coefficients, `SignReserve.grid_round]
  boundary env `LocalXII.Sampling.literal
    [`LocalXII.Sampling.unshifted, `SignReserve.placement, `SignReserve.works_of_reserve]
    [`SignReserve.reserve, `SignReserve.grid_round]
  boundary env `LocalXII.Advice.accept_iff
    [`LocalXII.Advice.check_exact, `LocalXII.Advice.live, `LocalXII.Advice.totals, `LocalXII.Advice.pascal]
    [`LocalXII.Advice.single_string]
  boundary env `LocalXII.Advice.malformed
    [`LocalXII.Advice.accept_iff]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Advice.any_width
    [`LocalXII.Advice.accept_iff, `LocalXII.Advice.certify, `LocalXII.Advice.cost, `LocalXII.Advice.size, `LocalXII.Advice.split_length, `LocalXII.Resources.double_uniform, `LocalXII.Reader.enough]
    [`LocalXII.Advice.single_string, `LocalXII.Reader.uniform]
  boundary env `LocalXII.Advice.lower_order
    [`LocalXII.Advice.any_width, `LocalXII.Advice.doubled_ok, `LocalXII.Spec.one_more]
    [`LocalXII.Advice.single_string]
  boundary env `LocalXII.Advice.single_string
    [`LocalXII.Advice.any_width, `LocalXII.Advice.advice_tape, `LocalXII.Advice.accept_iff]
    [`LocalXII.Reader.uniform]
  boundary env `LocalXII.Advice.progressions
    [`LocalXII.Advice.single_string, `LocalXII.Spec.progression, `LocalXII.Resources.generated_progression, `LocalXII.Reader.uniform]
    [`LocalXII.Inner.constructive]
  boundary env `LocalXII.Advice.slow
    [`LocalXII.Resources.generated_slow, `LocalXII.Reader.uniform]
    [`LocalXII.Advice.single_string]
  boundary env `LocalXII.Reader.full_word
    [`LocalXII.Reader.complete_eq, `LocalXII.Reader.batch_eq, `LocalXII.Full.batch_output]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Boundary.arbitrary_sets
    [`LocalXII.Boundary.subset, `LocalXII.Boundary.blank_offer, `LocalXII.Boundary.blank_slack, `LocalXII.theorem_four]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Demo.small_moments
    [`LocalXII.Demo.base_divides]
    [`LocalXII.Sampling.literal]
  boundary env `LocalXII.Demo.moments_reserve
    [`LocalXII.Demo.base_signed, `LocalXII.Demo.base_gcd, `LocalXII.Sampling.literal]
    [`SignReserve.grid_round]
  boundary env `LocalXII.Requests.identity_bound
    [`LocalXII.Requests.price_solve, `SignReserve.Budget.recovery, `LocalXII.Requests.lp_length, `LocalXII.Requests.det_length]
    [`LocalXII.Requests.price_suite]
  boundary env `LocalXII.Requests.price_suite
    [`LocalXII.Requests.degree_bound, `LocalXII.Requests.price_solve, `SignReserve.Budget.recovery]
    [`LocalXII.Requests.reserve]
  boundary env `LocalXII.Requests.reserve
    [`LocalXII.Requests.price_suite, `SignReserve.full_schedule]
    [`LocalXII.Reader.rational_site]
  boundary env `LocalXII.Requests.full_solve
    [`LocalXII.Requests.price_solve]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Requests.part_d
    [`LocalXII.Reader.rational_site, `LocalXII.Requests.site_invoice, `LocalXII.Requests.price_suite]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Requests.part_e
    [`LocalXII.Reader.partE, `LocalXII.Requests.pair_invoice, `LocalXII.Requests.invoice, `LocalXII.Requests.price_suite]
    [`LocalXII.Inner.constructive]
  boundary env `LocalXII.Requests.entry_price
    [`LocalXII.Requests.one_matrix, `LocalXII.Requests.design_size, `LocalXII.Requests.rhs_size, `LocalXII.Requests.det_length]
    [`LocalXII.Requests.price_solve]
  boundary env `LocalXII.Requests.two_budget
    [`LocalXII.Requests.stage_base, `LocalXII.Requests.one_budget, `LocalXII.Requests.extension_price]
    [`LocalXII.Requests.price_suite]
  boundary env `LocalXII.Requests.part_d_total
    [`LocalXII.Reader.rational_site, `LocalXII.Requests.site_cost, `LocalXII.Requests.combined, `LocalXII.Requests.entry_price, `LocalXII.Requests.price_suite]
    [`LocalXII.Reader.partE]
  boundary env `LocalXII.Requests.part_e_total
    [`LocalXII.Reader.partE, `LocalXII.Requests.sign_cost, `LocalXII.Requests.combined, `LocalXII.Requests.two_budget, `LocalXII.Requests.price_suite]
    [`LocalXII.Reader.partD_inner, `XII.cheb_exists]
  unless (← errors.get) == 0 do throw (IO.userError "Dependency tests failed")

def privateModule (m : Name) : Bool :=
  [`LocalXII, `SignReserve, `F167, `XII, `Arithmetic, `Biased, `Symmetry, `Obstruction, `PrimeNumberTheoremAnd].any
    (fun base => base.isPrefixOf m)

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
    unless kind == kindOf ci do throw (IO.userError s!"Indexed kind mismatch for {n}")
  if seen.isEmpty || refs == 0 then throw (IO.userError "Empty source index")
  IO.println s!"Checked {seen.size} indexed declarations, {refs} with stated roles."

def main (args : List String) : IO Unit := do
  let [mode, manifest, index, graph] := args | throw (IO.userError "Expected mode, module list, source index and graph path")
  unless mode = "replay" || mode = "inspect" || mode = "locate" do
    throw (IO.userError "Unknown mode")
  let expected := ((← IO.FS.readFile manifest).splitOn "\n").filter (!·.isEmpty)
  let mut modules := []
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `LocalXII.Audit}] {}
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
  IO.println s!"Project proof includes {privateCount} theorem declarations in {pmods} modules."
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
  inspectBoundaries src
  IO.println "All proof boundaries agree."
  if mode = "replay" then replayAll src roots graph
  else IO.println "Inspection only. No kernel replay requested."
