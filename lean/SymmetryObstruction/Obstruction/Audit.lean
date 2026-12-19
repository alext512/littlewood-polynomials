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
