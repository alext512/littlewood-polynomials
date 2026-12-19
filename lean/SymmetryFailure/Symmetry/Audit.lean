import Obstruction.Moments
import Obstruction.Expansion
import Obstruction.Cyclic
import Obstruction.Reduction
import Obstruction.Fold
import Obstruction.Residues
import Obstruction.Interval
import Obstruction.Block
import Obstruction.Shift
import Obstruction.Pairs
import Obstruction.Search
import Obstruction.Computation
import Obstruction.Enumeration
import Obstruction.Profiles
import Obstruction.Vector
import Obstruction.Patterns
import Obstruction.Scale
import Obstruction.Translate
import Obstruction.Bound
import Obstruction.Obstruction
import Biased.Model
import Biased.Product
import Biased.Angles
import Biased.Orthogonal
import Biased.Inversion
import Biased.Oscillator
import Biased.Rotation
import Biased.Taylor
import Biased.Chord
import Biased.Shift
import Biased.Decay
import Biased.Cone
import Biased.Small
import Biased.Arc
import Biased.Matched
import Biased.Average
import Biased.Lower
import Biased.Criterion
import Symmetry.Shift
import Symmetry.Budget
import Symmetry.Size
import Symmetry.Vandermonde
import Symmetry.Stencil
import Symmetry.Sampling
import Symmetry.Strides
import Symmetry.Local
import Symmetry.Extension
import Symmetry.Period
import Symmetry.LargeStep
import Symmetry.Power29
import Symmetry.Descent
import Symmetry.Split
import Symmetry.Scales
import Symmetry.Collapse
import Symmetry.Wide
import Symmetry.Margins
import Symmetry.Mode
import Symmetry.Box
import Symmetry.Pattern
import Symmetry.Ramification
import Symmetry.CyclicLift
import Symmetry.Parity
import Symmetry.Dyadic
import Symmetry.Explicit
import Symmetry.OddLift
import Symmetry.ShortLift
import Symmetry.Pairing
import Symmetry.Base
import Symmetry.Orbit
import Symmetry.Lengths
import Symmetry.Powers
import Symmetry.Frame
import Symmetry.ProfileCount
import Symmetry.Frequency
import Symmetry.Energy
import Symmetry.Test
import Symmetry.Conclusion
import Symmetry.Polynomial
import Symmetry.Partition
import Symmetry.Original
import Symmetry.Density

#print Symmetry.Littlewood
#print Symmetry.AtLeast
#print Symmetry.Exactly
#print Symmetry.Mirror
#print Symmetry.EqualPowers
#print Symmetry.Equipowerful
#print Symmetry.SetMirror
#print Symmetry.ExactConjecture
#print Symmetry.AtLeastConjecture
#print Symmetry.PartitionConjecture
#print Symmetry.Failure
#print Symmetry.Four
#print Symmetry.lengthAt
#print Symmetry.orderAt
#print Symmetry.pattern
#print Symmetry.profile
#print Symmetry.basic
#print Symmetry.strip
#print Symmetry.enlarge
#print Symmetry.mass
#print Symmetry.spacing
#print Symmetry.selectN
#print Symmetry.Base
#print Symmetry.Setup
#print Symmetry.Frame
#print Symmetry.Matched
#print Symmetry.Means
#print Symmetry.Plain
#print Symmetry.Repeats
#print Symmetry.act
#print Symmetry.delta
#print Symmetry.vand
#print Symmetry.stencil
#print Symmetry.height
#print Symmetry.tiny
#print Symmetry.window
#print Symmetry.phase
#print Symmetry.nearest
#print Symmetry.remainder
#print Symmetry.first
#print Symmetry.rounds
#print Symmetry.Orbit.powers
#print Symmetry.Orbit.decode
#print Symmetry.Orbit.profileWords
#print Symmetry.Orbit.solutions
#print Symmetry.Explicit.lcmTo
#print Symmetry.Explicit.n
#print Symmetry.Explicit.L
#print Symmetry.Explicit.B
#print Symmetry.Explicit.A
#print Symmetry.Explicit.b
#print Symmetry.Explicit.rExponent
#print Symmetry.Explicit.vExponent
#print Symmetry.Explicit.total
#print Obstruction.Signs
#print Obstruction.moment
#print Obstruction.Order
#print Obstruction.Exact
#print Obstruction.Symmetric
#print Obstruction.column
#print Obstruction.polynomial
#print Obstruction.D
#print Obstruction.expandAtOne
#print Obstruction.period
#print Obstruction.red
#print Obstruction.fiber
#print Obstruction.size
#print Obstruction.signed
#print Obstruction.Allowed
#print Obstruction.Reads
#print Obstruction.Layout
#print Obstruction.offset
#print Obstruction.Inside
#print Obstruction.readBlock
#print Obstruction.fill
#print Obstruction.shifted
#print Obstruction.Prefix
#print Obstruction.Pattern
#print Obstruction.Search.gen
#print Obstruction.Search.total
#print Obstruction.Search.check
#print Obstruction.Search.A
#print Obstruction.Search.B
#print Obstruction.Search.Ac
#print Obstruction.Search.Bc
#print Obstruction.Search.Fits
#print Obstruction.Search.positive
#print Obstruction.Search.word
#print Obstruction.Search.value
#print Obstruction.Search.score
#print Obstruction.Search.pass
#print Obstruction.Search.survivors
#print Obstruction.candidates
#print Obstruction.vector
#print Obstruction.Attainable
#print Obstruction.Precisely
#print Obstruction.Reflected
#print Biased.Table
#print Biased.Bias
#print Biased.Sample
#print Biased.Mode
#print Biased.Rounding
#print Biased.sign
#print Biased.tilt
#print Biased.variance
#print Biased.weight
#print Biased.output
#print Biased.ZeroEvent
#print Biased.probability
#print Biased.bounded
#print Biased.budget
#print Biased.phaseRow
#print Biased.residual
#print Biased.energy
#print Biased.cubic
#print Biased.Tested
#print Biased.Test
#print Biased.cis
#print Biased.step
#print Biased.char1
#print Biased.character
#print Biased.factor
#print Biased.transform
#print Biased.origin
#print Biased.centered
#print Biased.adjustment
#print Symmetry.FrequencyLower.scale
#print Symmetry.FrequencyLower.cost

#check @Obstruction.Order.weaken
#print axioms Obstruction.Order.weaken
#check @Obstruction.Order.balance
#print axioms Obstruction.Order.balance
#check @Obstruction.falling
#print axioms Obstruction.falling
#check @Obstruction.Order.mixed
#print axioms Obstruction.Order.mixed
#check @Obstruction.Order.column_zero
#print axioms Obstruction.Order.column_zero
#check @Obstruction.expand_D
#print axioms Obstruction.expand_D
#check @Obstruction.expand_column
#print axioms Obstruction.expand_column
#check @Obstruction.undo
#print axioms Obstruction.undo
#check @Obstruction.Order.dvd
#print axioms Obstruction.Order.dvd
#check @Obstruction.polynomial_coeff
#print axioms Obstruction.polynomial_coeff
#check @Obstruction.reduce_zero
#print axioms Obstruction.reduce_zero
#check @Obstruction.frob
#print axioms Obstruction.frob
#check @Obstruction.first_step
#print axioms Obstruction.first_step
#check @Obstruction.iterate_step
#print axioms Obstruction.iterate_step
#check @Obstruction.Order.cyclic
#print axioms Obstruction.Order.cyclic
#check @Obstruction.period_monic
#print axioms Obstruction.period_monic
#check @Obstruction.period_degree
#print axioms Obstruction.period_degree
#check @Obstruction.deg_mul
#print axioms Obstruction.deg_mul
#check @Obstruction.deg_lt
#print axioms Obstruction.deg_lt
#check @Obstruction.scale_mod
#print axioms Obstruction.scale_mod
#check @Obstruction.red_period
#print axioms Obstruction.red_period
#check @Obstruction.low_remainder
#print axioms Obstruction.low_remainder
#check @Obstruction.regroup
#print axioms Obstruction.regroup
#check @Obstruction.mono_reduction
#print axioms Obstruction.mono_reduction
#check @Obstruction.grouped
#print axioms Obstruction.grouped
#check @Obstruction.representative
#print axioms Obstruction.representative
#check @Obstruction.quotient
#print axioms Obstruction.quotient
#check @Obstruction.signed_parity
#print axioms Obstruction.signed_parity
#check @Obstruction.signed_bound
#print axioms Obstruction.signed_bound
#check @Obstruction.Reads.total
#print axioms Obstruction.Reads.total
#check @Obstruction.Reads.parity
#print axioms Obstruction.Reads.parity
#check @Obstruction.Reads.bound
#print axioms Obstruction.Reads.bound
#check @Obstruction.necessary
#print axioms Obstruction.necessary
#check @Obstruction.size_formula
#print axioms Obstruction.size_formula
#check @Obstruction.from_length
#print axioms Obstruction.from_length
#check @Obstruction.Layout.parity
#print axioms Obstruction.Layout.parity
#check @Obstruction.offset_cases
#print axioms Obstruction.offset_cases
#check @Obstruction.slot
#print axioms Obstruction.slot
#check @Obstruction.mirrored
#print axioms Obstruction.mirrored
#check @Obstruction.signed_mirror
#print axioms Obstruction.signed_mirror
#check @Obstruction.reads_mirror
#print axioms Obstruction.reads_mirror
#check @Obstruction.short_value
#print axioms Obstruction.short_value
#check @Obstruction.support
#print axioms Obstruction.support
#check @Obstruction.block_signs
#print axioms Obstruction.block_signs
#check @Obstruction.fill_read
#print axioms Obstruction.fill_read
#check @Obstruction.fill_supported
#print axioms Obstruction.fill_supported
#check @Obstruction.compress
#print axioms Obstruction.compress
#check @Obstruction.compress_sum
#print axioms Obstruction.compress_sum
#check @Obstruction.fill_constraints
#print axioms Obstruction.fill_constraints
#check @Obstruction.shift_zero
#print axioms Obstruction.shift_zero
#check @Obstruction.pascal
#print axioms Obstruction.pascal
#check @Obstruction.unit_shift
#print axioms Obstruction.unit_shift
#check @Obstruction.shift_iff
#print axioms Obstruction.shift_iff
#check @Obstruction.projection
#print axioms Obstruction.projection
#check @Obstruction.realize_vector
#print axioms Obstruction.realize_vector
#check @Obstruction.pairs
#print axioms Obstruction.pairs
#check @Obstruction.Pattern.no_pairs
#print axioms Obstruction.Pattern.no_pairs
#check @Obstruction.prime29
#print axioms Obstruction.prime29
#check @Obstruction.odd29
#print axioms Obstruction.odd29
#check @Obstruction.read_order
#print axioms Obstruction.read_order
#check @Obstruction.asymmetric
#print axioms Obstruction.asymmetric
#check @Obstruction.Search.computed
#print axioms Obstruction.Search.computed
#check @Obstruction.Search.third_length
#print axioms Obstruction.Search.third_length
#check @Obstruction.Search.top_out
#print axioms Obstruction.Search.top_out
#check @Obstruction.Search.Fits.less
#print axioms Obstruction.Search.Fits.less
#check @Obstruction.Search.Fits.split
#print axioms Obstruction.Search.Fits.split
#check @Obstruction.Search.Fits.bounds
#print axioms Obstruction.Search.Fits.bounds
#check @Obstruction.Search.Fits.keep
#print axioms Obstruction.Search.Fits.keep
#check @Obstruction.Search.complete
#print axioms Obstruction.Search.complete
#check @Obstruction.Search.sound
#print axioms Obstruction.Search.sound
#check @Obstruction.Search.mem_sets
#print axioms Obstruction.Search.mem_sets
#check @Obstruction.Search.mem_gen
#print axioms Obstruction.Search.mem_gen
#check @Obstruction.Search.lift_sets
#print axioms Obstruction.Search.lift_sets
#check @Obstruction.Search.cases_disjoint
#print axioms Obstruction.Search.cases_disjoint
#check @Obstruction.Search.inject_insert
#print axioms Obstruction.Search.inject_insert
#check @Obstruction.Search.distinct
#print axioms Obstruction.Search.distinct
#check @Obstruction.Search.one_distinct
#print axioms Obstruction.Search.one_distinct
#check @Obstruction.Search.filter_distinct
#print axioms Obstruction.Search.filter_distinct
#check @Obstruction.Search.family_card
#print axioms Obstruction.Search.family_card
#check @Obstruction.Search.mem_family
#print axioms Obstruction.Search.mem_family
#check @Obstruction.Search.signs_word
#print axioms Obstruction.Search.signs_word
#check @Obstruction.Search.word_positive
#print axioms Obstruction.Search.word_positive
#check @Obstruction.Search.positive_word
#print axioms Obstruction.Search.positive_word
#check @Obstruction.Search.hockey
#print axioms Obstruction.Search.hockey
#check @Obstruction.Search.word_score
#print axioms Obstruction.Search.word_score
#check @Obstruction.Search.score_eq
#print axioms Obstruction.Search.score_eq
#check @Obstruction.Search.pass_iff
#print axioms Obstruction.Search.pass_iff
#check @Obstruction.Search.first_score
#print axioms Obstruction.Search.first_score
#check @Obstruction.Search.balanced
#print axioms Obstruction.Search.balanced
#check @Obstruction.Search.survives
#print axioms Obstruction.Search.survives
#check @Obstruction.Search.pattern_iff
#print axioms Obstruction.Search.pattern_iff
#check @Obstruction.Search.first_iff
#print axioms Obstruction.Search.first_iff
#check @Obstruction.Search.family_one
#print axioms Obstruction.Search.family_one
#check @Obstruction.Search.check_iff
#print axioms Obstruction.Search.check_iff
#check @Obstruction.Search.clean
#print axioms Obstruction.Search.clean
#check @Obstruction.Search.clean_one
#print axioms Obstruction.Search.clean_one
#check @Obstruction.Search.family_next
#print axioms Obstruction.Search.family_next
#check @Obstruction.Search.family_two
#print axioms Obstruction.Search.family_two
#check @Obstruction.Search.family_three
#print axioms Obstruction.Search.family_three
#check @Obstruction.Search.family_four
#print axioms Obstruction.Search.family_four
#check @Obstruction.Search.four_sets
#print axioms Obstruction.Search.four_sets
#check @Obstruction.Search.none
#print axioms Obstruction.Search.none
#check @Obstruction.Search.counts
#print axioms Obstruction.Search.counts
#check @Obstruction.Search.complements
#print axioms Obstruction.Search.complements
#check @Obstruction.even_of_dyadic
#print axioms Obstruction.even_of_dyadic
#check @Obstruction.scale
#print axioms Obstruction.scale
#check @Obstruction.candidates_card
#print axioms Obstruction.candidates_card
#check @Obstruction.member_iff
#print axioms Obstruction.member_iff
#check @Obstruction.admissible
#print axioms Obstruction.admissible
#check @Obstruction.recover
#print axioms Obstruction.recover
#check @Obstruction.reconstruct
#print axioms Obstruction.reconstruct
#check @Obstruction.unique_vector
#print axioms Obstruction.unique_vector
#check @Obstruction.displayed
#print axioms Obstruction.displayed
#check @Obstruction.scores
#print axioms Obstruction.scores
#check @Obstruction.obstruction
#print axioms Obstruction.obstruction
#check @Obstruction.upper
#print axioms Obstruction.upper
#check @Obstruction.exact_at
#print axioms Obstruction.exact_at
#check @Obstruction.read_unique
#print axioms Obstruction.read_unique
#check @Obstruction.at_bound
#print axioms Obstruction.at_bound
#check @Obstruction.reflection_rule
#print axioms Obstruction.reflection_rule
#check @Obstruction.no_reflection
#print axioms Obstruction.no_reflection
#check @Obstruction.maximum
#print axioms Obstruction.maximum
#check @Obstruction.finite_obstruction
#print axioms Obstruction.finite_obstruction
#check @Biased.var_nonneg
#print axioms Biased.var_nonneg
#check @Biased.output_lt
#print axioms Biased.output_lt
#check @Biased.tilt_sum
#print axioms Biased.tilt_sum
#check @Biased.tilt_mean
#print axioms Biased.tilt_mean
#check @Biased.tilt_nonneg
#print axioms Biased.tilt_nonneg
#check @Biased.weight_nonneg
#print axioms Biased.weight_nonneg
#check @Biased.weight_sum
#print axioms Biased.weight_sum
#check @Biased.independent
#print axioms Biased.independent
#check @Biased.exists_signs
#print axioms Biased.exists_signs
#check @Biased.cis_zero
#print axioms Biased.cis_zero
#check @Biased.cis_re
#print axioms Biased.cis_re
#check @Biased.cis_im
#print axioms Biased.cis_im
#check @Biased.cis_norm
#print axioms Biased.cis_norm
#check @Biased.cis_add
#print axioms Biased.cis_add
#check @Biased.cis_nat
#print axioms Biased.cis_nat
#check @Biased.cis_sum
#print axioms Biased.cis_sum
#check @Biased.cis_turn
#print axioms Biased.cis_turn
#check @Biased.cis_full
#print axioms Biased.cis_full
#check @Biased.cis_integer
#print axioms Biased.cis_integer
#check @Biased.cis_ne
#print axioms Biased.cis_ne
#check @Biased.one_column
#print axioms Biased.one_column
#check @Biased.exact_zero
#print axioms Biased.exact_zero
#check @Biased.exchange
#print axioms Biased.exchange
#check @Biased.expectation
#print axioms Biased.expectation
#check @Biased.inversion
#print axioms Biased.inversion
#check @Biased.inversion_real
#print axioms Biased.inversion_real
#check @Biased.factor_re
#print axioms Biased.factor_re
#check @Biased.factor_im
#print axioms Biased.factor_im
#check @Biased.at_zero
#print axioms Biased.at_zero
#check @Biased.origin_term
#print axioms Biased.origin_term
#check @Biased.cos_deriv
#print axioms Biased.cos_deriv
#check @Biased.sin_deriv
#print axioms Biased.sin_deriv
#check @Biased.segment_bound
#print axioms Biased.segment_bound
#check @Biased.sine_upper
#print axioms Biased.sine_upper
#check @Biased.centered_re
#print axioms Biased.centered_re
#check @Biased.centered_im
#print axioms Biased.centered_im
#check @Biased.cosine_scaled
#print axioms Biased.cosine_scaled
#check @Biased.sine_scaled
#print axioms Biased.sine_scaled
#check @Biased.deriv_re
#print axioms Biased.deriv_re
#check @Biased.deriv_im
#print axioms Biased.deriv_im
#check @Biased.re_error
#print axioms Biased.re_error
#check @Biased.im_error
#print axioms Biased.im_error
#check @Biased.pointwise
#print axioms Biased.pointwise
#check @Biased.midpoint
#print axioms Biased.midpoint
#check @Biased.approx_chord
#print axioms Biased.approx_chord
#check @Biased.chord
#print axioms Biased.chord
#check @Biased.sine_lower
#print axioms Biased.sine_lower
#check @Biased.flip_integer
#print axioms Biased.flip_integer
#check @Biased.basis_shift
#print axioms Biased.basis_shift
#check @Biased.factor_shift
#print axioms Biased.factor_shift
#check @Biased.take_phase
#print axioms Biased.take_phase
#check @Biased.extract_phase
#print axioms Biased.extract_phase
#check @Biased.square_factor
#print axioms Biased.square_factor
#check @Biased.single_decay
#print axioms Biased.single_decay
#check @Biased.product_decay
#print axioms Biased.product_decay
#check @Biased.tail
#print axioms Biased.tail
#check @Biased.unit_distance
#print axioms Biased.unit_distance
#check @Biased.unit_real
#print axioms Biased.unit_real
#check @Biased.adjust_size
#print axioms Biased.adjust_size
#check @Biased.normalize
#print axioms Biased.normalize
#check @Biased.real_lower
#print axioms Biased.real_lower
#check @Biased.real_positive
#print axioms Biased.real_positive
#check @Biased.arc_real
#print axioms Biased.arc_real
#check @Biased.arc_imag
#print axioms Biased.arc_imag
#check @Biased.accumulated
#print axioms Biased.accumulated
#check @Biased.good
#print axioms Biased.good
#check @Biased.count_modes
#print axioms Biased.count_modes
#check @Biased.uniform
#print axioms Biased.uniform
#check @Biased.total
#print axioms Biased.total
#check @Biased.strengthened
#print axioms Biased.strengthened
#check @Biased.lower
#print axioms Biased.lower
#check @Biased.at_least_two
#print axioms Biased.at_least_two
#check @Biased.half
#print axioms Biased.half
#check @Biased.finite_fourier
#print axioms Biased.finite_fourier
#check @Biased.support
#print axioms Biased.support
#check @Biased.local_choices
#print axioms Biased.local_choices
#check @Symmetry.act_range
#print axioms Symmetry.act_range
#check @Symmetry.act_congr
#print axioms Symmetry.act_congr
#check @Symmetry.act_add
#print axioms Symmetry.act_add
#check @Symmetry.act_zero
#print axioms Symmetry.act_zero
#check @Symmetry.act_sub
#print axioms Symmetry.act_sub
#check @Symmetry.act_sum
#print axioms Symmetry.act_sum
#check @Symmetry.act_mono
#print axioms Symmetry.act_mono
#check @Symmetry.act_C
#print axioms Symmetry.act_C
#check @Symmetry.act_one
#print axioms Symmetry.act_one
#check @Symmetry.act_Xpow
#print axioms Symmetry.act_Xpow
#check @Symmetry.act_delta
#print axioms Symmetry.act_delta
#check @Symmetry.act_plus
#print axioms Symmetry.act_plus
#check @Symmetry.act_nil
#print axioms Symmetry.act_nil
#check @Symmetry.act_minus
#print axioms Symmetry.act_minus
#check @Symmetry.act_sumSeq
#print axioms Symmetry.act_sumSeq
#check @Symmetry.act_mul
#print axioms Symmetry.act_mul
#check @Symmetry.act_swap
#print axioms Symmetry.act_swap
#check @Symmetry.act_shift
#print axioms Symmetry.act_shift
#check @Symmetry.act_kill
#print axioms Symmetry.act_kill
#check @Symmetry.act_pow
#print axioms Symmetry.act_pow
#check @Symmetry.act_cast
#print axioms Symmetry.act_cast
#check @Symmetry.Budget.mono
#print axioms Symmetry.Budget.mono
#check @Symmetry.Budget.mul
#print axioms Symmetry.Budget.mul
#check @Symmetry.Budget.sub
#print axioms Symmetry.Budget.sub
#check @Symmetry.Budget.one
#print axioms Symmetry.Budget.one
#check @Symmetry.Budget.coeff
#print axioms Symmetry.Budget.coeff
#check @Symmetry.Budget.power
#print axioms Symmetry.Budget.power
#check @Symmetry.Budget.diff
#print axioms Symmetry.Budget.diff
#check @Symmetry.Budget.pow
#print axioms Symmetry.Budget.pow
#check @Symmetry.Budget.sum
#print axioms Symmetry.Budget.sum
#check @Symmetry.Budget.unshift
#print axioms Symmetry.Budget.unshift
#check @Symmetry.Budget.at_index
#print axioms Symmetry.Budget.at_index
#check @Symmetry.delta_degree
#print axioms Symmetry.delta_degree
#check @Symmetry.delta_le
#print axioms Symmetry.delta_le
#check @Symmetry.delta_ne
#print axioms Symmetry.delta_ne
#check @Symmetry.delta_dvd
#print axioms Symmetry.delta_dvd
#check @Symmetry.delta_one
#print axioms Symmetry.delta_one
#check @Symmetry.dp_le
#print axioms Symmetry.dp_le
#check @Symmetry.degree_of_dvd
#print axioms Symmetry.degree_of_dvd
#check @Symmetry.act_factor
#print axioms Symmetry.act_factor
#check @Symmetry.act_agree
#print axioms Symmetry.act_agree
#check @Symmetry.pairs
#print axioms Symmetry.pairs
#check @Symmetry.vand_constant
#print axioms Symmetry.vand_constant
#check @Symmetry.vand_order
#print axioms Symmetry.vand_order
#check @Symmetry.vand_period
#print axioms Symmetry.vand_period
#check @Symmetry.vand_degree
#print axioms Symmetry.vand_degree
#check @Symmetry.vand_det
#print axioms Symmetry.vand_det
#check @Symmetry.vand_budget
#print axioms Symmetry.vand_budget
#check @Symmetry.stencil_order
#print axioms Symmetry.stencil_order
#check @Symmetry.stencil_period
#print axioms Symmetry.stencil_period
#check @Symmetry.stencil_budget
#print axioms Symmetry.stencil_budget
#check @Symmetry.stencil_degree
#print axioms Symmetry.stencil_degree
#check @Symmetry.stencil_unit
#print axioms Symmetry.stencil_unit
#check @Symmetry.factorial_bound
#print axioms Symmetry.factorial_bound
#check @Symmetry.factorial_two
#print axioms Symmetry.factorial_two
#check @Symmetry.Plain.step
#print axioms Symmetry.Plain.step
#check @Symmetry.Plain.integral
#print axioms Symmetry.Plain.integral
#check @Symmetry.sample_forward
#print axioms Symmetry.sample_forward
#check @Symmetry.sample_reverse
#print axioms Symmetry.sample_reverse
#check @Symmetry.sample_plain
#print axioms Symmetry.sample_plain
#check @Symmetry.sample_integral
#print axioms Symmetry.sample_integral
#check @Symmetry.stride_room
#print axioms Symmetry.stride_room
#check @Symmetry.stride_sq
#print axioms Symmetry.stride_sq
#check @Symmetry.stride_good
#print axioms Symmetry.stride_good
#check @Symmetry.int_vanish
#print axioms Symmetry.int_vanish
#check @Symmetry.local_small
#print axioms Symmetry.local_small
#check @Symmetry.uniform_small
#print axioms Symmetry.uniform_small
#check @Symmetry.prolong_start
#print axioms Symmetry.prolong_start
#check @Symmetry.prolong_kill
#print axioms Symmetry.prolong_kill
#check @Symmetry.zero_stencil
#print axioms Symmetry.zero_stencil
#check @Symmetry.extend_recursion
#print axioms Symmetry.extend_recursion
#check @Symmetry.repeats_iff
#print axioms Symmetry.repeats_iff
#check @Symmetry.Repeats.mult
#print axioms Symmetry.Repeats.mult
#check @Symmetry.Repeats.remainder
#print axioms Symmetry.Repeats.remainder
#check @Symmetry.Repeats.op
#print axioms Symmetry.Repeats.op
#check @Symmetry.block_difference
#print axioms Symmetry.block_difference
#check @Symmetry.act_block
#print axioms Symmetry.act_block
#check @Symmetry.Repeats.block_sum
#print axioms Symmetry.Repeats.block_sum
#check @Symmetry.Repeats.block_pow
#print axioms Symmetry.Repeats.block_pow
#check @Symmetry.long_difference
#print axioms Symmetry.long_difference
#check @Symmetry.top_repeats
#print axioms Symmetry.top_repeats
#check @Symmetry.Integral.op
#print axioms Symmetry.Integral.op
#check @Symmetry.Integral.entry
#print axioms Symmetry.Integral.entry
#check @Symmetry.step_drop
#print axioms Symmetry.step_drop
#check @Symmetry.power_gap
#print axioms Symmetry.power_gap
#check @Symmetry.degree_cut
#print axioms Symmetry.degree_cut
#check @Symmetry.Multiple.op
#print axioms Symmetry.Multiple.op
#check @Symmetry.Multiple.sum
#print axioms Symmetry.Multiple.sum
#check @Symmetry.Multiple.factor
#print axioms Symmetry.Multiple.factor
#check @Symmetry.difference29
#print axioms Symmetry.difference29
#check @Symmetry.difference_step
#print axioms Symmetry.difference_step
#check @Symmetry.power_multiple
#print axioms Symmetry.power_multiple
#check @Symmetry.E_multiple
#print axioms Symmetry.E_multiple
#check @Symmetry.block_center
#print axioms Symmetry.block_center
#check @Symmetry.cancel_coprime
#print axioms Symmetry.cancel_coprime
#check @Symmetry.lower_divisibility
#print axioms Symmetry.lower_divisibility
#check @Symmetry.multiple_zero
#print axioms Symmetry.multiple_zero
#check @Symmetry.force_period
#print axioms Symmetry.force_period
#check @Symmetry.act_scale
#print axioms Symmetry.act_scale
#check @Symmetry.block_null
#print axioms Symmetry.block_null
#check @Symmetry.complement_pow
#print axioms Symmetry.complement_pow
#check @Symmetry.split_mode
#print axioms Symmetry.split_mode
#check @Symmetry.n_two_le
#print axioms Symmetry.n_two_le
#check @Symmetry.r_two_le
#print axioms Symmetry.r_two_le
#check @Symmetry.r_two_lt
#print axioms Symmetry.r_two_lt
#check @Symmetry.linear_budget
#print axioms Symmetry.linear_budget
#check @Symmetry.inv_product
#print axioms Symmetry.inv_product
#check @Symmetry.inv_two_lt_half
#print axioms Symmetry.inv_two_lt_half
#check @Symmetry.Setup.k_eq
#print axioms Symmetry.Setup.k_eq
#check @Symmetry.Setup.k_pos
#print axioms Symmetry.Setup.k_pos
#check @Symmetry.Setup.k_size
#print axioms Symmetry.Setup.k_size
#check @Symmetry.Setup.per_size
#print axioms Symmetry.Setup.per_size
#check @Symmetry.Setup.wide_order
#print axioms Symmetry.Setup.wide_order
#check @Symmetry.Setup.middle_order
#print axioms Symmetry.Setup.middle_order
#check @Symmetry.Setup.fine_order
#print axioms Symmetry.Setup.fine_order
#check @Symmetry.int_op_real
#print axioms Symmetry.int_op_real
#check @Symmetry.int_repeat_real
#print axioms Symmetry.int_repeat_real
#check @Symmetry.collapse
#print axioms Symmetry.collapse
#check @Symmetry.tiny_pos
#print axioms Symmetry.tiny_pos
#check @Symmetry.Setup.room_wide
#print axioms Symmetry.Setup.room_wide
#check @Symmetry.wide_sq
#print axioms Symmetry.wide_sq
#check @Symmetry.exact_sup
#print axioms Symmetry.exact_sup
#check @Symmetry.make_global
#print axioms Symmetry.make_global
#check @Symmetry.sum_budget
#print axioms Symmetry.sum_budget
#check @Symmetry.base29
#print axioms Symmetry.base29
#check @Symmetry.integer_gap
#print axioms Symmetry.integer_gap
#check @Symmetry.stride_margin
#print axioms Symmetry.stride_margin
#check @Symmetry.step_margin
#print axioms Symmetry.step_margin
#check @Symmetry.Setup.period_window
#print axioms Symmetry.Setup.period_window
#check @Symmetry.Setup.test_fit
#print axioms Symmetry.Setup.test_fit
#check @Symmetry.Setup.test_delta
#print axioms Symmetry.Setup.test_delta
#check @Symmetry.Setup.test_vand
#print axioms Symmetry.Setup.test_vand
#check @Symmetry.op_small
#print axioms Symmetry.op_small
#check @Symmetry.op_truncate
#print axioms Symmetry.op_truncate
#check @Symmetry.mode_global
#print axioms Symmetry.mode_global
#check @Symmetry.mode
#print axioms Symmetry.mode
#check @Symmetry.Box.stride
#print axioms Symmetry.Box.stride
#check @Symmetry.Box.cycle
#print axioms Symmetry.Box.cycle
#check @Symmetry.Box.pad_sum
#print axioms Symmetry.Box.pad_sum
#check @Symmetry.Box.step_sum
#print axioms Symmetry.Box.step_sum
#check @Symmetry.Box.step_bound
#print axioms Symmetry.Box.step_bound
#check @Symmetry.Box.lower
#print axioms Symmetry.Box.lower
#check @Symmetry.Box.step_period
#print axioms Symmetry.Box.step_period
#check @Symmetry.Box.step_kills
#print axioms Symmetry.Box.step_kills
#check @Symmetry.Box.make
#print axioms Symmetry.Box.make
#check @Symmetry.box_means
#print axioms Symmetry.box_means
#check @Symmetry.pattern_size
#print axioms Symmetry.pattern_size
#check @Symmetry.pattern_balance
#print axioms Symmetry.pattern_balance
#check @Symmetry.profile_pairing
#print axioms Symmetry.profile_pairing
#check @Symmetry.adjusted_order
#print axioms Symmetry.adjusted_order
#check @Symmetry.adjusted_poly
#print axioms Symmetry.adjusted_poly
#check @Symmetry.profile_order
#print axioms Symmetry.profile_order
#check @Symmetry.phi_mul
#print axioms Symmetry.phi_mul
#check @Symmetry.phi_value
#print axioms Symmetry.phi_value
#check @Symmetry.period_subtract
#print axioms Symmetry.period_subtract
#check @Symmetry.ramification
#print axioms Symmetry.ramification
#check @Symmetry.delta_mod
#print axioms Symmetry.delta_mod
#check @Symmetry.to_step
#print axioms Symmetry.to_step
#check @Symmetry.ramification_pow
#print axioms Symmetry.ramification_pow
#check @Symmetry.lift_plain
#print axioms Symmetry.lift_plain
#check @Symmetry.lift_step
#print axioms Symmetry.lift_step
#check @Symmetry.bit29
#print axioms Symmetry.bit29
#check @Symmetry.bit_sign
#print axioms Symmetry.bit_sign
#check @Symmetry.profile_bit
#print axioms Symmetry.profile_bit
#check @Symmetry.block_one
#print axioms Symmetry.block_one
#check @Symmetry.block_cycle
#print axioms Symmetry.block_cycle
#check @Symmetry.block_parity
#print axioms Symmetry.block_parity
#check @Symmetry.bit_map
#print axioms Symmetry.bit_map
#check @Symmetry.bit_delta
#print axioms Symmetry.bit_delta
#check @Symmetry.bit_nonzero
#print axioms Symmetry.bit_nonzero
#check @Symmetry.bit_power
#print axioms Symmetry.bit_power
#check @Symmetry.dyadic_order
#print axioms Symmetry.dyadic_order
#check @Symmetry.Explicit.lcmTo_dvd_iff
#print axioms Symmetry.Explicit.lcmTo_dvd_iff
#check @Symmetry.Explicit.period
#print axioms Symmetry.Explicit.period
#check @Symmetry.Explicit.period_spec
#print axioms Symmetry.Explicit.period_spec
#check @Symmetry.Explicit.parameters
#print axioms Symmetry.Explicit.parameters
#check @Symmetry.Explicit.first_length
#print axioms Symmetry.Explicit.first_length
#check @Symmetry.Explicit.products
#print axioms Symmetry.Explicit.products
#check @Symmetry.Explicit.margins
#print axioms Symmetry.Explicit.margins
#check @Symmetry.Explicit.layout
#print axioms Symmetry.Explicit.layout
#check @Symmetry.Explicit.obstruction_at_n
#print axioms Symmetry.Explicit.obstruction_at_n
#check @Symmetry.Explicit.means_at_n
#print axioms Symmetry.Explicit.means_at_n
#check @Symmetry.bit_coprime
#print axioms Symmetry.bit_coprime
#check @Symmetry.bit_correct
#print axioms Symmetry.bit_correct
#check @Symmetry.cycle_factor
#print axioms Symmetry.cycle_factor
#check @Symmetry.odd_lift
#print axioms Symmetry.odd_lift
#check @Symmetry.bit_width
#print axioms Symmetry.bit_width
#check @Symmetry.block_degree
#print axioms Symmetry.block_degree
#check @Symmetry.Matched.bounded
#print axioms Symmetry.Matched.bounded
#check @Symmetry.Matched.on_cycle
#print axioms Symmetry.Matched.on_cycle
#check @Symmetry.Matched.pair
#print axioms Symmetry.Matched.pair
#check @Symmetry.Matched.parity
#print axioms Symmetry.Matched.parity
#check @Symmetry.even_phase
#print axioms Symmetry.even_phase
#check @Symmetry.strip_spec
#print axioms Symmetry.strip_spec
#check @Symmetry.basic_spec
#print axioms Symmetry.basic_spec
#check @Symmetry.mod29
#print axioms Symmetry.mod29
#check @Symmetry.Base.generous
#print axioms Symmetry.Base.generous
#check @Symmetry.Base.nonzero
#print axioms Symmetry.Base.nonzero
#check @Symmetry.Base.residue
#print axioms Symmetry.Base.residue
#check @Symmetry.Base.divides
#print axioms Symmetry.Base.divides
#check @Symmetry.Base.all_steps
#print axioms Symmetry.Base.all_steps
#check @Symmetry.Orbit.flip_lt
#print axioms Symmetry.Orbit.flip_lt
#check @Symmetry.Orbit.flip_twice
#print axioms Symmetry.Orbit.flip_twice
#check @Symmetry.Orbit.transitive
#print axioms Symmetry.Orbit.transitive
#check @Symmetry.Orbit.move_signs
#print axioms Symmetry.Orbit.move_signs
#check @Symmetry.Orbit.affine
#print axioms Symmetry.Orbit.affine
#check @Symmetry.Orbit.move_order
#print axioms Symmetry.Orbit.move_order
#check @Symmetry.Orbit.flip_fiber
#print axioms Symmetry.Orbit.flip_fiber
#check @Symmetry.Orbit.fiber_lt
#print axioms Symmetry.Orbit.fiber_lt
#check @Symmetry.Orbit.move_signed
#print axioms Symmetry.Orbit.move_signed
#check @Symmetry.Orbit.read_entry
#print axioms Symmetry.Orbit.read_entry
#check @Symmetry.Orbit.identify
#print axioms Symmetry.Orbit.identify
#check @Symmetry.Orbit.transport
#print axioms Symmetry.Orbit.transport
#check @Symmetry.Orbit.all_profiles
#print axioms Symmetry.Orbit.all_profiles
#check @Symmetry.spacing_mod
#print axioms Symmetry.spacing_mod
#check @Symmetry.select_mod
#print axioms Symmetry.select_mod
#check @Symmetry.select_bounds
#print axioms Symmetry.select_bounds
#check @Symmetry.mass_lower
#print axioms Symmetry.mass_lower
#check @Symmetry.mass_upper
#print axioms Symmetry.mass_upper
#check @Symmetry.mass_margin
#print axioms Symmetry.mass_margin
#check @Symmetry.select_zone
#print axioms Symmetry.select_zone
#check @Symmetry.select_setup
#print axioms Symmetry.select_setup
#check @Symmetry.difference_linear
#print axioms Symmetry.difference_linear
#check @Symmetry.difference_next
#print axioms Symmetry.difference_next
#check @Symmetry.power_order
#print axioms Symmetry.power_order
#check @Symmetry.powers_plain
#print axioms Symmetry.powers_plain
#check @Symmetry.integer_moment
#print axioms Symmetry.integer_moment
#check @Symmetry.divisibility
#print axioms Symmetry.divisibility
#check @Symmetry.chosen_frame
#print axioms Symmetry.chosen_frame
#check @Symmetry.family_frame
#print axioms Symmetry.family_frame
#check @Symmetry.Frame.zpos
#print axioms Symmetry.Frame.zpos
#check @Symmetry.Frame.cop
#print axioms Symmetry.Frame.cop
#check @Symmetry.Frame.even
#print axioms Symmetry.Frame.even
#check @Symmetry.Frame.big
#print axioms Symmetry.Frame.big
#check @Symmetry.Frame.layout
#print axioms Symmetry.Frame.layout
#check @Symmetry.Frame.integer
#print axioms Symmetry.Frame.integer
#check @Symmetry.Frame.means
#print axioms Symmetry.Frame.means
#check @Symmetry.Orbit.signs_decode
#print axioms Symmetry.Orbit.signs_decode
#check @Symmetry.Orbit.perm_invol
#print axioms Symmetry.Orbit.perm_invol
#check @Symmetry.Orbit.decode_perm
#print axioms Symmetry.Orbit.decode_perm
#check @Symmetry.Orbit.mem_profileWords
#print axioms Symmetry.Orbit.mem_profileWords
#check @Symmetry.Orbit.group_le
#print axioms Symmetry.Orbit.group_le
#check @Symmetry.Orbit.equal_groups
#print axioms Symmetry.Orbit.equal_groups
#check @Symmetry.Orbit.zero_iff
#print axioms Symmetry.Orbit.zero_iff
#check @Symmetry.Orbit.total_le
#print axioms Symmetry.Orbit.total_le
#check @Symmetry.Orbit.atom
#print axioms Symmetry.Orbit.atom
#check @Symmetry.Orbit.probability_le
#print axioms Symmetry.Orbit.probability_le
#check @Symmetry.Orbit.rate
#print axioms Symmetry.Orbit.rate
#check @Symmetry.Orbit.bound_count
#print axioms Symmetry.Orbit.bound_count
#check @Symmetry.Orbit.per_profile
#print axioms Symmetry.Orbit.per_profile
#check @Symmetry.Orbit.many
#print axioms Symmetry.Orbit.many
#check @Symmetry.power_budget
#print axioms Symmetry.power_budget
#check @Symmetry.modulus_two
#print axioms Symmetry.modulus_two
#check @Symmetry.phase_plain
#print axioms Symmetry.phase_plain
#check @Symmetry.nearest_bound
#print axioms Symmetry.nearest_bound
#check @Symmetry.residual_eq
#print axioms Symmetry.residual_eq
#check @Symmetry.log_cost
#print axioms Symmetry.log_cost
#check @Symmetry.square_bound
#print axioms Symmetry.square_bound
#check @Symmetry.tiny_square
#print axioms Symmetry.tiny_square
#check @Symmetry.tiny_cubic
#print axioms Symmetry.tiny_cubic
#check @Symmetry.close_frequency
#print axioms Symmetry.close_frequency
#check @Symmetry.test
#print axioms Symmetry.test
#check @Symmetry.has_signs
#print axioms Symmetry.has_signs
#check @Symmetry.count_signs
#print axioms Symmetry.count_signs
#check @Symmetry.frame_failure
#print axioms Symmetry.frame_failure
#check @Symmetry.frame_profiles
#print axioms Symmetry.frame_profiles
#check @Symmetry.family
#print axioms Symmetry.family
#check @Symmetry.unbounded
#print axioms Symmetry.unbounded
#check @Symmetry.counterexample
#print axioms Symmetry.counterexample
#check @Symmetry.order_succ_iff
#print axioms Symmetry.order_succ_iff
#check @Symmetry.exact_divisibility
#print axioms Symmetry.exact_divisibility
#check @Symmetry.to_polynomial
#print axioms Symmetry.to_polynomial
#check @Symmetry.of_polynomial
#print axioms Symmetry.of_polynomial
#check @Symmetry.polynomial_failure
#print axioms Symmetry.polynomial_failure
#check @Symmetry.encode_signs
#print axioms Symmetry.encode_signs
#check @Symmetry.equip_iff
#print axioms Symmetry.equip_iff
#check @Symmetry.positives_iff
#print axioms Symmetry.positives_iff
#check @Symmetry.partition_failure
#print axioms Symmetry.partition_failure
#check @Symmetry.Failure.polynomials
#print axioms Symmetry.Failure.polynomials
#check @Symmetry.original_unbounded
#print axioms Symmetry.original_unbounded
#check @Symmetry.disproof
#print axioms Symmetry.disproof
#check @Symmetry.FrequencyLower.round_step
#print axioms Symmetry.FrequencyLower.round_step
#check @Symmetry.FrequencyLower.block_index
#print axioms Symmetry.FrequencyLower.block_index
#check @Symmetry.FrequencyLower.progression
#print axioms Symmetry.FrequencyLower.progression
#check @Symmetry.FrequencyLower.valid
#print axioms Symmetry.FrequencyLower.valid
#check @Symmetry.FrequencyLower.block
#print axioms Symmetry.FrequencyLower.block
#check @Symmetry.FrequencyLower.jump_size
#print axioms Symmetry.FrequencyLower.jump_size
#check @Symmetry.FrequencyLower.low_scale
#print axioms Symmetry.FrequencyLower.low_scale
#check @Symmetry.FrequencyLower.final_size
#print axioms Symmetry.FrequencyLower.final_size
#check @Symmetry.FrequencyLower.many_frames
#print axioms Symmetry.FrequencyLower.many_frames
#check @Symmetry.FrequencyLower.frequent_failures
#print axioms Symmetry.FrequencyLower.frequent_failures
