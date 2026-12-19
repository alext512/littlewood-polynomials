import LeastLength.Graph
import LeastLength.Rows
import LeastLength.Cutoff
import LeastLength.Cost
import LeastLength.Levels
import LeastLength.Complete
import LeastLength.Dyadic
import LeastLength.Products
import LeastLength.Compulsory
import LeastLength.Missing
import LeastLength.OddPart
import LeastLength.Signs
import LeastLength.Minimum
import LeastLength.Plateau
import LeastLength.Exact
import LeastLength.Consequences

#print LeastLength.Valid
#print LeastLength.power
#print LeastLength.ph
#print LeastLength.cutoff
#print LeastLength.box
#print LeastLength.Graph
#print LeastLength.Graph.low
#print LeastLength.Graph.high
#print LeastLength.Graph.feasible
#print LeastLength.Graph.mu
#print LeastLength.price
#print LeastLength.threshold
#print LeastLength.below
#print LeastLength.through
#print LeastLength.minus
#print LeastLength.plus
#print LeastLength.feasible
#print LeastLength.mu
#print LeastLength.lower
#print LeastLength.basket
#print LeastLength.factors
#print LeastLength.forced
#print LeastLength.first
#print LeastLength.U
#print LeastLength.candidate
#print LeastLength.twoPart
#print LeastLength.OddLaw
#print LeastLength.Required
#print LeastLength.missing
#print LeastLength.rowTest
#print LeastLength.second
#print LeastLength.checked
#print LeastLength.ceilingLaw
#print LeastLength.poly
#print LeastLength.Signs
#print LeastLength.AtLeast
#print LeastLength.Ordinary
#print LeastLength.Reflected
#print LeastLength.ShortLaw
#print LeastLength.Minima
#print LeastLength.Fits
#print LeastLength.Supply

#check @LeastLength.Graph.mono_sum
#print axioms LeastLength.Graph.mono_sum
#check @LeastLength.Graph.low_mono
#print axioms LeastLength.Graph.low_mono
#check @LeastLength.Graph.below
#print axioms LeastLength.Graph.below
#check @LeastLength.Graph.bounded
#print axioms LeastLength.Graph.bounded
#check @LeastLength.Graph.exists_feasible
#print axioms LeastLength.Graph.exists_feasible
#check @LeastLength.Graph.entry_le
#print axioms LeastLength.Graph.entry_le
#check @LeastLength.Graph.positive
#print axioms LeastLength.Graph.positive
#check @LeastLength.Graph.right_gap
#print axioms LeastLength.Graph.right_gap
#check @LeastLength.Graph.left_gap
#print axioms LeastLength.Graph.left_gap
#check @LeastLength.Graph.attained
#print axioms LeastLength.Graph.attained
#check @LeastLength.Graph.ceiling
#print axioms LeastLength.Graph.ceiling
#check @LeastLength.Graph.test
#print axioms LeastLength.Graph.test
#check @LeastLength.Graph.characterize
#print axioms LeastLength.Graph.characterize
#check @LeastLength.Valid.base
#print axioms LeastLength.Valid.base
#check @LeastLength.Valid.pos
#print axioms LeastLength.Valid.pos
#check @LeastLength.Valid.pos_real
#print axioms LeastLength.Valid.pos_real
#check @LeastLength.Valid.le_power
#print axioms LeastLength.Valid.le_power
#check @LeastLength.Valid.ph_pos
#print axioms LeastLength.Valid.ph_pos
#check @LeastLength.Valid.real_ph
#print axioms LeastLength.Valid.real_ph
#check @LeastLength.Valid.ph_eq
#print axioms LeastLength.Valid.ph_eq
#check @LeastLength.Valid.le_ph
#print axioms LeastLength.Valid.le_ph
#check @LeastLength.Valid.ph_bound
#print axioms LeastLength.Valid.ph_bound
#check @LeastLength.Valid.pow_ph
#print axioms LeastLength.Valid.pow_ph
#check @LeastLength.mem_box
#print axioms LeastLength.mem_box
#check @LeastLength.anchor
#print axioms LeastLength.anchor
#check @LeastLength.Valid.weight_pos
#print axioms LeastLength.Valid.weight_pos
#check @LeastLength.Valid.price_pos
#print axioms LeastLength.Valid.price_pos
#check @LeastLength.strict_cross
#print axioms LeastLength.strict_cross
#check @LeastLength.closed_cross
#print axioms LeastLength.closed_cross
#check @LeastLength.square_le_pow
#print axioms LeastLength.square_le_pow
#check @LeastLength.past_cutoff
#print axioms LeastLength.past_cutoff
#check @LeastLength.excluded
#print axioms LeastLength.excluded
#check @LeastLength.excluded_at_two
#print axioms LeastLength.excluded_at_two
#check @LeastLength.second_automatic
#print axioms LeastLength.second_automatic
#check @LeastLength.basket_valid
#print axioms LeastLength.basket_valid
#check @LeastLength.factors_pos
#print axioms LeastLength.factors_pos
#check @LeastLength.forced_pos
#print axioms LeastLength.forced_pos
#check @LeastLength.log_factors
#print axioms LeastLength.log_factors
#check @LeastLength.first_iff
#print axioms LeastLength.first_iff
#check @LeastLength.flip_iff
#print axioms LeastLength.flip_iff
#check @LeastLength.second_iff
#print axioms LeastLength.second_iff
#check @LeastLength.basket_eq
#print axioms LeastLength.basket_eq
#check @LeastLength.log_forced
#print axioms LeastLength.log_forced
#check @LeastLength.log_two_pos
#print axioms LeastLength.log_two_pos
#check @LeastLength.outside
#print axioms LeastLength.outside
#check @LeastLength.floor_bound
#print axioms LeastLength.floor_bound
#check @LeastLength.cap_exists
#print axioms LeastLength.cap_exists
#check @LeastLength.covered
#print axioms LeastLength.covered
#check @LeastLength.mem_below
#print axioms LeastLength.mem_below
#check @LeastLength.mem_through
#print axioms LeastLength.mem_through
#check @LeastLength.before
#print axioms LeastLength.before
#check @LeastLength.ordered
#print axioms LeastLength.ordered
#check @LeastLength.strict_full
#print axioms LeastLength.strict_full
#check @LeastLength.closed_full
#print axioms LeastLength.closed_full
#check @LeastLength.finite_at
#print axioms LeastLength.finite_at
#check @LeastLength.crossing_least
#print axioms LeastLength.crossing_least
#check @LeastLength.identify
#print axioms LeastLength.identify
#check @LeastLength.mu_pos
#print axioms LeastLength.mu_pos
#check @LeastLength.completed
#print axioms LeastLength.completed
#check @LeastLength.characterize
#print axioms LeastLength.characterize
#check @LeastLength.criterion
#print axioms LeastLength.criterion
#check @LeastLength.log_floor
#print axioms LeastLength.log_floor
#check @LeastLength.all_basket
#print axioms LeastLength.all_basket
#check @LeastLength.all_test
#print axioms LeastLength.all_test
#check @LeastLength.full_cost
#print axioms LeastLength.full_cost
#check @LeastLength.lower_test
#print axioms LeastLength.lower_test
#check @LeastLength.empty_at
#print axioms LeastLength.empty_at
#check @LeastLength.search_exists
#print axioms LeastLength.search_exists
#check @LeastLength.first_bounds
#print axioms LeastLength.first_bounds
#check @LeastLength.bracket
#print axioms LeastLength.bracket
#check @LeastLength.integer_bracket
#print axioms LeastLength.integer_bracket
#check @LeastLength.factor_count
#print axioms LeastLength.factor_count
#check @LeastLength.factors_dvd
#print axioms LeastLength.factors_dvd
#check @LeastLength.factors_odd
#print axioms LeastLength.factors_odd
#check @LeastLength.whole_power
#print axioms LeastLength.whole_power
#check @LeastLength.U_gt
#print axioms LeastLength.U_gt
#check @LeastLength.U_pos
#print axioms LeastLength.U_pos
#check @LeastLength.U_dvd
#print axioms LeastLength.U_dvd
#check @LeastLength.least_two
#print axioms LeastLength.least_two
#check @LeastLength.candidate_gt
#print axioms LeastLength.candidate_gt
#check @LeastLength.forced_dvd
#print axioms LeastLength.forced_dvd
#check @LeastLength.compulsory
#print axioms LeastLength.compulsory
#check @LeastLength.all_shorter
#print axioms LeastLength.all_shorter
#check @LeastLength.arithmetic_lower
#print axioms LeastLength.arithmetic_lower
#check @LeastLength.missing_valid
#print axioms LeastLength.missing_valid
#check @LeastLength.first_missing
#print axioms LeastLength.first_missing
#check @LeastLength.cut_second
#print axioms LeastLength.cut_second
#check @LeastLength.convert_second
#print axioms LeastLength.convert_second
#check @LeastLength.tower
#print axioms LeastLength.tower
#check @LeastLength.dyadic_part
#print axioms LeastLength.dyadic_part
#check @LeastLength.unchanged
#print axioms LeastLength.unchanged
#check @LeastLength.scaling
#print axioms LeastLength.scaling
#check @LeastLength.exact_second
#print axioms LeastLength.exact_second
#check @LeastLength.three_big
#print axioms LeastLength.three_big
#check @LeastLength.twice
#print axioms LeastLength.twice
#check @LeastLength.finite_exact
#print axioms LeastLength.finite_exact
#check @LeastLength.Reflected.ordinary
#print axioms LeastLength.Reflected.ordinary
#check @LeastLength.signs_reduce
#print axioms LeastLength.signs_reduce
#check @LeastLength.series_dvd
#print axioms LeastLength.series_dvd
#check @LeastLength.frobenius
#print axioms LeastLength.frobenius
#check @LeastLength.odd_quotient
#print axioms LeastLength.odd_quotient
#check @LeastLength.two_necessary
#print axioms LeastLength.two_necessary
#check @LeastLength.necessity
#print axioms LeastLength.necessity
#check @LeastLength.first_odd
#print axioms LeastLength.first_odd
#check @LeastLength.first_pos
#print axioms LeastLength.first_pos
#check @LeastLength.no_shorter
#print axioms LeastLength.no_shorter
#check @LeastLength.attained_minimum
#print axioms LeastLength.attained_minimum
#check @LeastLength.dyadic_fit
#print axioms LeastLength.dyadic_fit
#check @LeastLength.with_supply
#print axioms LeastLength.with_supply
#check @LeastLength.downward
#print axioms LeastLength.downward
#check @LeastLength.divides_product
#print axioms LeastLength.divides_product
#check @LeastLength.read_equal
#print axioms LeastLength.read_equal
#check @LeastLength.read_first
#print axioms LeastLength.read_first
#check @LeastLength.missing_bound
#print axioms LeastLength.missing_bound
#check @LeastLength.graph_bounds
#print axioms LeastLength.graph_bounds
#check @LeastLength.plateau
#print axioms LeastLength.plateau
#check @LeastLength.count_below
#print axioms LeastLength.count_below
#check @LeastLength.present_iff
#print axioms LeastLength.present_iff
#check @LeastLength.forced_iff
#print axioms LeastLength.forced_iff
#check @LeastLength.exact_threshold
#print axioms LeastLength.exact_threshold
#check @LeastLength.integer_minimum
#print axioms LeastLength.integer_minimum
#check @LeastLength.graph_minimum
#print axioms LeastLength.graph_minimum
#check @LeastLength.certificate
#print axioms LeastLength.certificate
