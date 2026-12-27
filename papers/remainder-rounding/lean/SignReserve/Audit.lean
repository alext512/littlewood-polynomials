import SignReserve.Theorem

/- The inventory includes every named theorem declared in these modules.
Both the high-level statement and the direct coordinate statement are printed. -/

#print SignReserve.N
#print SignReserve.M
#print SignReserve.C0
#print SignReserve.J0
#print SignReserve.J
#print SignReserve.Signed
#print SignReserve.GcdOf
#print SignReserve.column
#print SignReserve.Bit
#print SignReserve.SignedOn
#print SignReserve.OddOn
#print SignReserve.Light
#print SignReserve.Universal
#print SignReserve.Box
#print SignReserve.allowance
#print SignReserve.Realizes
#print SignReserve.Keeps
#print SignReserve.Works
#print SignReserve.Ordinary
#print SignReserve.Extreme
#print SignReserve.Slot
#print SignReserve.site
#print SignReserve.Spanner
#print SignReserve.Short
#print SignReserve.ExactQuery
#print SignReserve.ExactDet
#print SignReserve.Budget
#print SignReserve.pointBits
#print SignReserve.recoveryBits
#print SignReserve.rhsBits
#print SignReserve.coordBits
#print SignReserve.lpBits
#print SignReserve.QuerySize
#print SignReserve.QuestionBounds
#print SignReserve.Certified
#print SignReserve.lpCount
#print SignReserve.lpLimit
#print SignReserve.refDet
#print SignReserve.refQuery
#print SignReserve.firstPrime
#print SignReserve.fixedSites
#print SignReserve.construct
#print SignReserve.patchSigns
#print SignReserve.word
#print SignReserve.correctionSet
#print SignReserve.signWord

#check SignReserve.Signed.gcd
#check SignReserve.GcdOf.rank
#check SignReserve.GcdOf.all
#check SignReserve.GcdOf.invert
#check SignReserve.grid_kernel
#check SignReserve.grid_round
#check SignReserve.coefficients
#check SignReserve.slot_cost
#check SignReserve.choice_count
#check SignReserve.single_mean
#check SignReserve.exterior_of_full
#check SignReserve.Universal.after_rounding
#check SignReserve.Universal.vertex
#check SignReserve.coset
#check SignReserve.ordinary
#check SignReserve.erasures
#check SignReserve.simultaneous
#check SignReserve.neither
#check SignReserve.theorem_one
#check SignReserve.coordinate_statement
#check SignReserve.search
#check SignReserve.tickets_cost
#check SignReserve.Scale.buffer
#check SignReserve.Scale.limits
#check SignReserve.small_point
#check SignReserve.Short.rational
#check SignReserve.finite_algorithm
#check SignReserve.solve_spec
#check SignReserve.Budget.recovery
#check SignReserve.reduction
#check SignReserve.discover_exact
#check SignReserve.low_exact
#check SignReserve.columns_exact
#check SignReserve.corrector
#check SignReserve.patch_exact
#check SignReserve.patch_keep
#check SignReserve.full_schedule
#check SignReserve.word_correct
#check SignReserve.refQuery_exact
#check SignReserve.refDet_exact
#check SignReserve.substitutes
#check SignReserve.from_data
#check SignReserve.count_pair
#check SignReserve.count_test
#check SignReserve.exterior_boundary

-- Signed
#print axioms SignReserve.generator
#print axioms SignReserve.Comb.mul
#print axioms SignReserve.Comb.sub
#print axioms SignReserve.Comb.normalize
#print axioms SignReserve.minimal
#print axioms SignReserve.Signed.ne
#print axioms SignReserve.Signed.top
#print axioms SignReserve.Signed.orient
#print axioms SignReserve.lifts_ne
#print axioms SignReserve.Signed.certificate

-- Gcd
#print axioms SignReserve.Signed.finish
#print axioms SignReserve.GcdOf.unique
#print axioms SignReserve.Signed.gcd
#print axioms SignReserve.GcdOf.bezout
#print axioms SignReserve.GcdOf.base
#print axioms SignReserve.GcdOf.rank
#print axioms SignReserve.GcdOf.nz

-- Window
#print axioms SignReserve.pack_coeff
#print axioms SignReserve.pack_back
#print axioms SignReserve.small_sum
#print axioms SignReserve.pack_width
#print axioms SignReserve.sub_small
#print axioms SignReserve.add_small
#print axioms SignReserve.shift_pack
#print axioms SignReserve.W_pos
#print axioms SignReserve.W_big
#print axioms SignReserve.lift_degree
#print axioms SignReserve.lift_coeff
#print axioms SignReserve.fitted

-- Column
#print axioms SignReserve.toR_inj
#print axioms SignReserve.toR_zero
#print axioms SignReserve.toR_add
#print axioms SignReserve.toR_sub
#print axioms SignReserve.toR_smul
#print axioms SignReserve.toR_sum
#print axioms SignReserve.init_col
#print axioms SignReserve.basis_start
#print axioms SignReserve.comb_width
#print axioms SignReserve.comb_zero
#print axioms SignReserve.drop_shift

-- Direction
#print axioms SignReserve.dependence
#print axioms SignReserve.boundaryTime_spec

-- Mixed
#print axioms SignReserve.movable_iff
#print axioms SignReserve.fewer

-- Sampling
#print axioms SignReserve.interpolate

-- Height
#print axioms SignReserve.int_two
#print axioms SignReserve.Signed.no_int_root
#print axioms SignReserve.Signed.eval_bound
#print axioms SignReserve.GcdOf.height

-- Entry
#print axioms SignReserve.recurrence
#print axioms SignReserve.entry_bound
#print axioms SignReserve.real_bound

-- Roots
#print axioms SignReserve.simple_power
#print axioms SignReserve.mult_simple
#print axioms SignReserve.expand_mult
#print axioms SignReserve.power_order
#print axioms SignReserve.dvd_from_mult
#print axioms SignReserve.mult_of_dvd

-- Dilation
#print axioms SignReserve.GcdOf.sub
#print axioms SignReserve.GcdOf.root
#print axioms SignReserve.GcdOf.all_closed
#print axioms SignReserve.GcdOf.all
#print axioms SignReserve.GcdOf.stable
#print axioms SignReserve.GcdOf.invert_closed
#print axioms SignReserve.GcdOf.invert

-- Round
#print axioms SignReserve.round_degree
#print axioms SignReserve.round_coeff
#print axioms SignReserve.round_product
#print axioms SignReserve.Signed.unit_bound
#print axioms SignReserve.Signed.expand_bound
#print axioms SignReserve.window_round

-- Grid
#print axioms SignReserve.grid_kernel
#print axioms SignReserve.block_independent
#print axioms SignReserve.basis_expansion
#print axioms SignReserve.grid_round

-- Spanner
#print axioms SignReserve.swap_volume
#print axioms SignReserve.Spanner.coefficients
#print axioms SignReserve.Spanner.light
#print axioms SignReserve.first_volume
#print axioms SignReserve.fixed_basis

-- Minor
#print axioms SignReserve.minor_bound
#print axioms SignReserve.volume_bound

-- Rational
#print axioms SignReserve.Short.weaken
#print axioms SignReserve.Short.reindex
#print axioms SignReserve.Short.bound
#print axioms SignReserve.square_det
#print axioms SignReserve.int_minor_bound
#print axioms SignReserve.square_short

-- Gram
#print axioms SignReserve.innerZ_bound
#print axioms SignReserve.product_inner
#print axioms SignReserve.gram_independent
#print axioms SignReserve.system_short
#print axioms SignReserve.Independent.card

-- Stride
#print axioms SignReserve.Bit.neg
#print axioms SignReserve.Bit.mul
#print axioms SignReserve.Bit.sq
#print axioms SignReserve.Bit.abs
#print axioms SignReserve.Signed.endpoint
#print axioms SignReserve.edge_mem
#print axioms SignReserve.active_bound
#print axioms SignReserve.active_bit
#print axioms SignReserve.span_bound
#print axioms SignReserve.base_add
#print axioms SignReserve.hit_edge
#print axioms SignReserve.hit_lt
#print axioms SignReserve.hit_inj
#print axioms SignReserve.hit_stride
#print axioms SignReserve.sites_in
#print axioms SignReserve.sites_card

-- Copies
#print axioms SignReserve.relation
#print axioms SignReserve.copied
#print axioms SignReserve.copy_signs

-- Choices
#print axioms SignReserve.through_card
#print axioms SignReserve.chosen
#print axioms SignReserve.choice_hits
#print axioms SignReserve.choice_count
#print axioms SignReserve.choice_exists

-- Average
#print axioms SignReserve.single_mean

-- Box
#print axioms SignReserve.Box.weaken
#print axioms SignReserve.Box.add
#print axioms SignReserve.rate_nonneg
#print axioms SignReserve.transfer
#print axioms SignReserve.charges

-- Vertex
#print axioms SignReserve.move
#print axioms SignReserve.reduce
#print axioms SignReserve.Box.sparse

-- Nearest
#print axioms SignReserve.near_bit
#print axioms SignReserve.near_diff
#print axioms SignReserve.half_light
#print axioms SignReserve.nearest_light

-- Freeze
#print axioms SignReserve.locked
#print axioms SignReserve.fewer_if_dependent
#print axioms SignReserve.freeze
#print axioms SignReserve.locked_count

-- SmallPoint
#print axioms SignReserve.lock_height
#print axioms SignReserve.frozen_height
#print axioms SignReserve.pointBits_mono
#print axioms SignReserve.small_point

-- PinSearch
#print axioms SignReserve.take_length
#print axioms SignReserve.take_spec
#print axioms SignReserve.trial_size
#print axioms SignReserve.trial_mem

-- PinFace
#print axioms SignReserve.pin_row
#print axioms SignReserve.agrees_iff
#print axioms SignReserve.cold_value
#print axioms SignReserve.select_maximal

-- PinRank
#print axioms SignReserve.MaxPins.pinned
#print axioms SignReserve.MaxPins.rank
#print axioms SignReserve.MaxPins.locked
#print axioms SignReserve.MaxPins.short

-- Recover
#print axioms SignReserve.recover_exact
#print axioms SignReserve.solve_spec

-- Parity
#print axioms SignReserve.OddOn.twice
#print axioms SignReserve.SignedOn.odd
#print axioms SignReserve.OddOn.difference
#print axioms SignReserve.Realizes.signed
#print axioms SignReserve.Keeps.realizes
#print axioms SignReserve.assemble

-- Scan
#print axioms SignReserve.scan_some
#print axioms SignReserve.scan_none
#print axioms SignReserve.swap_size
#print axioms SignReserve.in_swaps

-- Greedy
#print axioms SignReserve.cover_eq
#print axioms SignReserve.pick_spec
#print axioms SignReserve.paint_hit
#print axioms SignReserve.paint_bit
#print axioms SignReserve.paint_eq

-- Install
#print axioms SignReserve.install_spec

-- Placement
#print axioms SignReserve.SignedOn.empty
#print axioms SignReserve.SignedOn.flip
#print axioms SignReserve.SignedOn.sign
#print axioms SignReserve.SignedOn.join
#print axioms SignReserve.placement
#print axioms SignReserve.digit_bit
#print axioms SignReserve.digit_total
#print axioms SignReserve.digit_row

-- Scale
#print axioms SignReserve.N_big
#print axioms SignReserve.J_big
#print axioms SignReserve.length_min
#print axioms SignReserve.Scale.deep
#print axioms SignReserve.Scale.fits
#print axioms SignReserve.Scale.short
#print axioms SignReserve.Scale.room
#print axioms SignReserve.Scale.wide
#print axioms SignReserve.Scale.capacity
#print axioms SignReserve.Scale.cost

-- Path
#print axioms SignReserve.Scale.inside
#print axioms SignReserve.Scale.initial
#print axioms SignReserve.path_start
#print axioms SignReserve.Scale.in_range
#print axioms SignReserve.Scale.top_in
#print axioms SignReserve.Scale.transfer

-- Tracks
#print axioms SignReserve.round_at
#print axioms SignReserve.initial_track
#print axioms SignReserve.anchor_lt
#print axioms SignReserve.tracks

-- Gather
#print axioms SignReserve.gather_sum
#print axioms SignReserve.gather_bound
#print axioms SignReserve.move_window

-- Motion
#print axioms SignReserve.current_spot
#print axioms SignReserve.next_spot
#print axioms SignReserve.step

-- Terminal
#print axioms SignReserve.terminal

-- Coefficients
#print axioms SignReserve.site_lt
#print axioms SignReserve.telescope
#print axioms SignReserve.pay_window
#print axioms SignReserve.coefficients
#print axioms SignReserve.slot_cost

-- Reserve
#print axioms SignReserve.Universal.zero
#print axioms SignReserve.scale_of
#print axioms SignReserve.Scale.enough
#print axioms SignReserve.reserve_for
#print axioms SignReserve.reserve

-- Lift
#print axioms SignReserve.Universal.correct
#print axioms SignReserve.Universal.integral
#print axioms SignReserve.Universal.after_rounding
#print axioms SignReserve.Universal.lift

-- Fill
#print axioms SignReserve.outer_exists
#print axioms SignReserve.half_spec
#print axioms SignReserve.fill_ok

-- Exterior
#print axioms SignReserve.IsOuter.on_columns
#print axioms SignReserve.Universal.outer_step

-- SmallOuter
#print axioms SignReserve.on_subset
#print axioms SignReserve.small_outer

-- Strips
#print axioms SignReserve.floor_exists
#print axioms SignReserve.shrink_cap

-- SmallInner
#print axioms SignReserve.bounded_iff
#print axioms SignReserve.augmented_row
#print axioms SignReserve.strip_augment
#print axioms SignReserve.strip_project
#print axioms SignReserve.small_inner

-- Search
#print axioms SignReserve.cast_score
#print axioms SignReserve.swapLoop_ok
#print axioms SignReserve.search

-- Coordinates
#print axioms SignReserve.IsDet.score
#print axioms SignReserve.rows_update
#print axioms SignReserve.rows_det
#print axioms SignReserve.IsDet.coefs
#print axioms SignReserve.IsDet.expansion

-- Packet
#print axioms SignReserve.scaled_sum
#print axioms SignReserve.sent_track

-- Ships
#print axioms SignReserve.ships
#print axioms SignReserve.amount_spec

-- Image
#print axioms SignReserve.pad_sum
#print axioms SignReserve.move_relation
#print axioms SignReserve.first_block

-- Baseline
#print axioms SignReserve.baseline_value

-- Stencil
#print axioms SignReserve.stencil_card
#print axioms SignReserve.step_pos
#print axioms SignReserve.shift_read
#print axioms SignReserve.shift_small
#print axioms SignReserve.shift_fits
#print axioms SignReserve.shift_zero

-- Span
#print axioms SignReserve.generator_row
#print axioms SignReserve.stencil_span
#print axioms SignReserve.feasible

-- Tickets
#print axioms SignReserve.tickets_all
#print axioms SignReserve.tickets_once
#print axioms SignReserve.tickets_cost
#print axioms SignReserve.Scale.buffer
#print axioms SignReserve.ticket_sum

-- WindowCode
#print axioms SignReserve.shift_invariant
#print axioms SignReserve.localCode_ok

-- Slack
#print axioms SignReserve.allowance_eq
#print axioms SignReserve.exterior_of_full

-- Main
#print axioms SignReserve.Works.full
#print axioms SignReserve.works_of_reserve
#print axioms SignReserve.erasures
#print axioms SignReserve.Works.ordinary
#print axioms SignReserve.ordinary
#print axioms SignReserve.J_mono
#print axioms SignReserve.simultaneous

-- Constructor
#print axioms SignReserve.prepare_ok
#print axioms SignReserve.Valid.emit_ok
#print axioms SignReserve.prepared_works
#print axioms SignReserve.makeLayout_works

-- Code
#print axioms SignReserve.code_ok
#print axioms SignReserve.emit_code

-- Run
#print axioms SignReserve.applyLayout_ok
#print axioms SignReserve.chosen_spanner
#print axioms SignReserve.ready_ok
#print axioms SignReserve.run_ok

-- Oracle
#print axioms SignReserve.ShortOuter.valid
#print axioms SignReserve.ShortFloor.valid
#print axioms SignReserve.short_outer_exists
#print axioms SignReserve.short_floor_exists
#print axioms SignReserve.primitives
#print axioms SignReserve.Short.rational

-- LPInner
#print axioms SignReserve.inner_all
#print axioms SignReserve.inner_size
#print axioms SignReserve.inner_exact

-- MonicProgram
#print axioms SignReserve.check_all
#print axioms SignReserve.check_size
#print axioms SignReserve.unitAt_cast
#print axioms SignReserve.design_read
#print axioms SignReserve.rank_fits
#print axioms SignReserve.monic_possible

-- Detect
#print axioms SignReserve.point_read
#print axioms SignReserve.annihilates
#print axioms SignReserve.design_value
#print axioms SignReserve.design_lower
#print axioms SignReserve.design_low

-- Ask
#print axioms SignReserve.asks_size
#print axioms SignReserve.take_sub
#print axioms SignReserve.asks_sub
#print axioms SignReserve.ask_budget

-- Rank
#print axioms SignReserve.inputRow_eq
#print axioms SignReserve.discover_exact
#print axioms SignReserve.low_exact
#print axioms SignReserve.design_budget

-- Columns
#print axioms SignReserve.table_size
#print axioms SignReserve.row_size
#print axioms SignReserve.table_column
#print axioms SignReserve.columns_exact

-- LPOuter
#print axioms SignReserve.outer_all
#print axioms SignReserve.outer_size
#print axioms SignReserve.outer_exact

-- RecoveryBits
#print axioms SignReserve.Budget.recovery

-- Dimensions
#print axioms SignReserve.long_J
#print axioms SignReserve.long_C
#print axioms SignReserve.Scale.limits
#print axioms SignReserve.rhs_large
#print axioms SignReserve.mass_bound
#print axioms SignReserve.box_bound
#print axioms SignReserve.light_bound

-- Digits
#print axioms SignReserve.floor_bound
#print axioms SignReserve.Short.floor
#print axioms SignReserve.nat_lp
#print axioms SignReserve.IsDet.height
#print axioms SignReserve.IsDet.ratio
#print axioms SignReserve.col_cap

-- Limits
#print axioms SignReserve.grid_bound
#print axioms SignReserve.baseline_bound
#print axioms SignReserve.outer_query

-- InnerLimits
#print axioms SignReserve.window_query
#print axioms SignReserve.inner_queries

-- TrackBits
#print axioms SignReserve.Short.scale
#print axioms SignReserve.path_lt
#print axioms SignReserve.frame_bits
#print axioms SignReserve.anchor_bits
#print axioms SignReserve.track_bits

-- Reflection
#print axioms SignReserve.neither

-- Coset
#print axioms SignReserve.coset

-- Certified
#print axioms SignReserve.output_box
#print axioms SignReserve.certified

-- Queries
#print axioms SignReserve.outside_budget
#print axioms SignReserve.QuerySize.inside_budget
#print axioms SignReserve.query_count

-- Decision
#print axioms SignReserve.reduction

-- Automatic
#print axioms SignReserve.firstPrime_spec
#print axioms SignReserve.sites_eq
#print axioms SignReserve.construct_eq

-- Result
#print axioms SignReserve.theorem_one
#print axioms SignReserve.finite_algorithm

-- Statement
#print axioms SignReserve.box_coordinates
#print axioms SignReserve.coordinate_statement

-- Backend
#print axioms SignReserve.unique_query
#print axioms SignReserve.unique_det
#print axioms SignReserve.independent_backend

-- Whole
#print axioms SignReserve.same_word
#print axioms SignReserve.corrector
#print axioms SignReserve.word_correct

-- Reference
#print axioms SignReserve.refDet_exact
#print axioms SignReserve.testPoint_exact
#print axioms SignReserve.refQuery_exact

-- FromData
#print axioms SignReserve.substitutes
#print axioms SignReserve.from_data

-- Work
#print axioms SignReserve.first_limits
#print axioms SignReserve.full_schedule

-- Extreme
#print axioms SignReserve.Extreme.sparse

-- Ties
#print axioms SignReserve.nearest_iff
#print axioms SignReserve.tied_light
#print axioms SignReserve.Universal.vertex

-- Repair
#print axioms SignReserve.patch_exact
#print axioms SignReserve.patch_keep

-- Edge
#print axioms SignReserve.count_pair
#print axioms SignReserve.count_column
#print axioms SignReserve.count_inputs
#print axioms SignReserve.count_test
#print axioms SignReserve.all_plus_fails

-- Theorem
#print axioms SignReserve.exterior_boundary
