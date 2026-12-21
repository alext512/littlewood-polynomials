import Arithmetic.BinaryRoots
import Arithmetic.ComponentShort
import Arithmetic.CycloNorm
import Arithmetic.DroppedFrequency
import Arithmetic.ExactJumps
import Arithmetic.Five
import Arithmetic.FourIntervals
import Arithmetic.LongGrades
import Arithmetic.Paper
import Arithmetic.PointwiseQuarter
import Arithmetic.ProfileTest
import Arithmetic.RatioBoundary
import Arithmetic.Screen
import Arithmetic.SettledContrast

open Arithmetic

#print Arithmetic.signs
#print Arithmetic.Mirror
#print Arithmetic.AtLeast
#print Arithmetic.Exact
#print Arithmetic.orderPoly
#print Arithmetic.mult
#print Arithmetic.retained
#print Arithmetic.Admissible
#print Arithmetic.Realizes
#print Arithmetic.Success
#print Arithmetic.Box
#check Arithmetic.finite_necessity
#print axioms Arithmetic.finite_necessity
#print axioms Arithmetic.Parity.quotient_iff
#print axioms Arithmetic.Success.strict_order
#print axioms Arithmetic.Success.even
#print axioms Arithmetic.AtLeast.required_divisor
#print axioms Arithmetic.Box.required_divisor
#print axioms Arithmetic.Feasible.representative_iff
#print axioms Arithmetic.Realizes.remainder_iff
#print axioms Arithmetic.Box.coarsen
#print axioms Arithmetic.witnesses_congr
#check Arithmetic.necessity
#check Arithmetic.full_necessity
#check Arithmetic.orders_below_cap
#check Arithmetic.outer_below_cap
#check Arithmetic.Fourier.hit_probability
#check Arithmetic.Fourier.count_asymmetric
#print axioms Arithmetic.necessity
#print axioms Arithmetic.full_necessity
#print axioms Arithmetic.orders_below_cap
#print axioms Arithmetic.outer_below_cap
#print axioms Arithmetic.Fourier.hit_probability
#print axioms Arithmetic.Fourier.count_all
#print axioms Arithmetic.Fourier.count_asymmetric
#check Arithmetic.PerRequest.simultaneous
#check Arithmetic.through_le
#check Arithmetic.decisions
#check Arithmetic.holes_le
#check Arithmetic.room_eventually
#check Arithmetic.Success.odd_lift
#print axioms Arithmetic.PerRequest.simultaneous
#print axioms Arithmetic.through_le
#print axioms Arithmetic.decisions
#print axioms Arithmetic.holes_le
#print axioms Arithmetic.Decides.free_spectrum
#print axioms Arithmetic.max_order_exists
#print axioms Arithmetic.Success.odd_lift
#print axioms Arithmetic.room_eventually
#print axioms Arithmetic.Lift.odd
#check Arithmetic.Component.twenty_six
#print axioms Arithmetic.Component.twenty_six
#print axioms Arithmetic.Component.Complete.assemble
#print Arithmetic.PreparedAt
#print Arithmetic.CloseAt
#print Arithmetic.CountsAt
#check Arithmetic.counts_of_close_prepared
#check Arithmetic.class_count
#check Arithmetic.Fourier.exact_count
#print axioms Arithmetic.counts_of_close_prepared
#print axioms Arithmetic.Fourier.exact_count
#print axioms Arithmetic.coord_norm
#print axioms Arithmetic.Fourier.mode_folded
#check Arithmetic.prepared_eventually
#check Arithmetic.coarse_inner
#check Arithmetic.Success.raw
#print axioms Arithmetic.prepared_eventually
#print axioms Arithmetic.coarse_inner
#print axioms Arithmetic.scalar_mem
#print axioms Arithmetic.Aligned.fill
#print axioms Arithmetic.top_real
#print axioms Arithmetic.average_four
#check Arithmetic.CloseRow.chain
#check Arithmetic.Chain.two_factorials
#check Arithmetic.Deep.rigid
#check Arithmetic.close_eventually
#check Arithmetic.counts_eventually
#print Arithmetic.Realizations
#check Arithmetic.theorem_one
#check Arithmetic.simultaneous_decisions
#print axioms Arithmetic.CloseRow.chain
#print axioms Arithmetic.Chain.two_factorials
#print axioms Arithmetic.Deep.rigid
#print axioms Arithmetic.close_eventually
#print axioms Arithmetic.reflection_sign
#print axioms Arithmetic.counts_eventually
#print axioms Arithmetic.theorem_one
#print axioms Arithmetic.simultaneous_decisions
#print Arithmetic.Outer
#print Arithmetic.Inner
#print Arithmetic.Disagrees
#print Arithmetic.exceptions
#print Arithmetic.through
#print Arithmetic.hole
#print Arithmetic.holesThrough
#print Arithmetic.Decides
#print Arithmetic.PerRequest
#print Arithmetic.ByBlock
#print Arithmetic.UpTo
#print Arithmetic.FirstMissing
#print Arithmetic.Regime
#check Arithmetic.Roster.interval
#check Arithmetic.Cut.restore
#check Arithmetic.Cut.variation
#check Arithmetic.Regime.stride_limit
#check Arithmetic.Regime.core_limit
#check Arithmetic.proposition_two
#check Arithmetic.Regime.group_transfer
#check Arithmetic.GapGroup.spacing
#check Arithmetic.Regime.gap_exponent
#check Arithmetic.per_request
#check Arithmetic.outside_exceptions
#check Arithmetic.theorem_two
#print axioms Arithmetic.Roster.interval
#print axioms Arithmetic.Cut.restore
#print axioms Arithmetic.Cut.variation
#print axioms Arithmetic.Regime.stride_limit
#print axioms Arithmetic.Regime.core_limit
#print axioms Arithmetic.proposition_two
#print axioms Arithmetic.GapGroup.spacing
#print axioms Arithmetic.Regime.gap_exponent
#print axioms Arithmetic.per_request
#print axioms Arithmetic.block_eighth
#print axioms Arithmetic.through_eighth
#print axioms Arithmetic.holes_eighth
#print axioms Arithmetic.outside_exceptions
#print axioms Arithmetic.theorem_two

#print Obstruction.Order
#print Obstruction.Exact
#check Symmetry.divisibility
#print Arithmetic.block
#print Arithmetic.InBlock
#print Arithmetic.ell
#print Arithmetic.scale
#print Arithmetic.cap
#print Arithmetic.height
#print Arithmetic.eps
#print Arithmetic.Allowed
#print Arithmetic.score
#print Arithmetic.cost
#print Arithmetic.orders
#print Arithmetic.powers
#print Arithmetic.extra
#print Arithmetic.factor
#print Arithmetic.listPoly
#print Arithmetic.margin
#print Arithmetic.ones
#print Arithmetic.wordPoly
#print Arithmetic.Meets
#print Arithmetic.ClassMirror
#print Arithmetic.Parity
#print Arithmetic.Feasible
#print Arithmetic.Witness
#print Arithmetic.witnesses
#print Arithmetic.Reflection
#print Arithmetic.QuotientTest
#print Arithmetic.Accepts
#print Arithmetic.ClassCount
#check Arithmetic.inward_exponent
#check Arithmetic.uniform_radius
#check Arithmetic.box_classes
#check Arithmetic.quotient_one
#check Arithmetic.cap_mandatory_limit
#check Arithmetic.uniform_list
#check Arithmetic.retained_dimension
#check Arithmetic.LocalFourier.lemma_one
#check Arithmetic.Grid.lemma_two
#check Arithmetic.Grid.suborder
#check Arithmetic.Grid.seventeen
#check Arithmetic.Harmonic.eighteen
#check Arithmetic.Harmonic.Resolution.nineteen
#check Arithmetic.Harmonic.Resolution.twenty
#check Arithmetic.Grid.uniform_cost
#check Arithmetic.Legendre.thirty_one
#check Arithmetic.Legendre.thirty_two
#check Arithmetic.Legendre.correction
#check Arithmetic.Legendre.thirty_three
#check Arithmetic.Grid.resolved_close
#check Arithmetic.Grid.strict_uniform
#check Arithmetic.Grid.manuscript_one
#check Arithmetic.thirty_four
#check Arithmetic.Roster.thirty_five
#check Arithmetic.forty
#check Arithmetic.forty_one
#check Arithmetic.proposition_one
#check Arithmetic.manuscript_quarter
#check Arithmetic.forty_six
#check Arithmetic.Legendre.repair
#check Arithmetic.Roster.forty_eight
#check Arithmetic.exact_binary_root
#check Arithmetic.fifty
#check Arithmetic.ContinuousTime.fifty_two
#check Arithmetic.ContinuousTime.fifty_four
#check Arithmetic.ContinuousTime.fifty_five
#check Arithmetic.ContinuousTime.sixty_two
#check Arithmetic.ContinuousTime.active_gain
#check Arithmetic.ContinuousTime.manuscript_transfer
#check Arithmetic.ContinuousTime.seventy
#check Arithmetic.ContinuousTime.uniform_eighth
#check Arithmetic.ContinuousTime.manuscript_two
#check Arithmetic.joint_critical
#check Arithmetic.Jumps.example_integrals
#check Arithmetic.class_list_bits
#check Arithmetic.finite_classes
#check Arithmetic.trial_size
#check Arithmetic.LP.rational_iff_real
#check Arithmetic.outer_check
#check Arithmetic.inner_check
#check Arithmetic.reject_certificate
#check Arithmetic.progression_test
#check Arithmetic.progression_power_sums
#check Arithmetic.progression_binomial_sums
#check Arithmetic.Examples.box_twelve
#check Arithmetic.Examples.maximum_fortyEight
#check Arithmetic.Examples.coarse_contrast
#print axioms Arithmetic.quotient_one
#print axioms Arithmetic.cap_mandatory_limit
#print axioms Arithmetic.LocalFourier.lemma_one
#print axioms Arithmetic.Grid.lemma_two
#print axioms Arithmetic.Grid.manuscript_one
#print axioms Arithmetic.manuscript_quarter
#check Arithmetic.long_grades
#check Arithmetic.large_quotients
#check Arithmetic.Regime.forty_three
#check Arithmetic.Regime.end_limit
#check Arithmetic.Lone.at_missing
#check Arithmetic.Lone.zero_component
#check Arithmetic.Roster.reset_all
#check Arithmetic.ContinuousTime.fifty_one
#check Arithmetic.ContinuousTime.smooth_little_o
#check Arithmetic.ContinuousTime.Drop.projected
#check Arithmetic.ContinuousTime.Drop.retain
#check Arithmetic.ContinuousTime.Drop.factor
#check Arithmetic.ContinuousTime.choose_local
#check Arithmetic.ContinuousTime.from_local_profiles
#print Arithmetic.ContinuousTime.Observation
#check Arithmetic.ContinuousTime.asymptotic_observation
#print axioms Arithmetic.large_quotients
#print axioms Arithmetic.Regime.forty_three
#print axioms Arithmetic.Regime.end_asymptotic
#print axioms Arithmetic.Roster.reset_all
#print axioms Arithmetic.ContinuousTime.fifty_one
#print axioms Arithmetic.ContinuousTime.Drop.projected
#print axioms Arithmetic.ContinuousTime.asymptotic_observation
#print axioms Arithmetic.ContinuousTime.manuscript_transfer
#print axioms Arithmetic.ContinuousTime.manuscript_two
#print axioms Arithmetic.joint_critical
#print axioms Arithmetic.Jumps.example_integrals
#check Arithmetic.Jumps.exact_example
#print axioms Arithmetic.Jumps.exact_example
#print axioms Arithmetic.outer_check
#print axioms Arithmetic.inner_check
#print axioms Arithmetic.reject_certificate
#print axioms Arithmetic.progression_test
#check Arithmetic.Legendre.single_expansion
#check Arithmetic.Legendre.legendre_edge
#check Arithmetic.Legendre.legendre_pad
#check Arithmetic.Legendre.shorter_pad
#print axioms Arithmetic.Legendre.legendre_edge
#check Arithmetic.clear_remainder
#check Arithmetic.Realizes.exact_data
#print Arithmetic.Paper.Contrast
#check Arithmetic.Paper.contrast_density
#print axioms Arithmetic.Paper.contrast_density
#print axioms Arithmetic.Examples.box_twelve
#print axioms Arithmetic.Examples.coarse_contrast
#print Arithmetic.Littlewood
#print Arithmetic.Paper.Request
#print Arithmetic.Paper.ExactRequest
#print Arithmetic.Paper.Count
#print Arithmetic.Paper.Gap
#print Arithmetic.Paper.exceptional
#print Arithmetic.Paper.cumulative
#print Arithmetic.Paper.DecidesAll
#print Arithmetic.Paper.Hole
#check Arithmetic.Littlewood.unique
#check Arithmetic.count_littlewood
#check Arithmetic.root_cast
#check Arithmetic.same_sums
#check Arithmetic.Paper.finite_obstruction
#check Arithmetic.Paper.one
#check Arithmetic.Paper.two
#check Arithmetic.Paper.outside
#check Arithmetic.Paper.maximum_exact
#check Arithmetic.Paper.hole_count
#print axioms Arithmetic.Paper.one
#print axioms Arithmetic.Paper.two
#print axioms Arithmetic.Paper.outside
#print axioms Arithmetic.Paper.hole_count

-- Additional executable and finite results.
#check Arithmetic.saturated_iff
#check Arithmetic.Machine.fixed_iff
#check Arithmetic.Machine.runTest_iff
#check Arithmetic.Machine.fullTest_iff
#check Arithmetic.Machine.outer
#check Arithmetic.Machine.inner
#print Arithmetic.Machine.answer
#print Arithmetic.Machine.flagged
#check Arithmetic.Machine.sound
#check Arithmetic.Machine.simultaneous
#check Arithmetic.Machine.flagged_exact
#check Arithmetic.Machine.flagged_count
#check Arithmetic.Machine.screen_eq
#check Arithmetic.Machine.decides
#check Arithmetic.Machine.checkLength_eq
#check Arithmetic.Paper.settled_density
#print axioms Arithmetic.saturated_iff
#print axioms Arithmetic.Machine.runTest_iff
#print axioms Arithmetic.Machine.fullTest_iff
#print axioms Arithmetic.Machine.sound
#print axioms Arithmetic.Machine.flagged_count
#print axioms Arithmetic.Machine.checkLength_eq
#print axioms Arithmetic.Paper.settled_density
