import Nine.Rows
import Nine.Differences
import Nine.Thirds
import Nine.Lattice
import Nine.Exchange
import Nine.Projection
import Nine.Caps
import Nine.Parities
import Nine.Gain
import Nine.Arithmetic
import Nine.Witness
import Nine.Constraints
import Nine.Exclusion
import Nine.Lower
import Nine.Table
import Nine.Bottleneck
import Nine.Profiles
import Nine.Maxima
import Nine.Polynomial
import Nine.Rotate
import Nine.Interpretation
import Nine.Formula
import Nine.Thresholds

#print Nine.diff
#print Nine.delta
#print Nine.Cyclic
#print Nine.proj
#print Nine.Flat
#print Nine.Layer
#print Nine.power
#print Nine.order
#print Nine.forward
#print Nine.inverse
#print Nine.height
#print Nine.shape
#print Nine.band
#print Nine.unitCost
#print Nine.scale
#print Nine.target
#print Nine.build
#print Nine.size
#print Nine.res
#print Nine.center
#print Nine.wanted
#print Nine.member
#print Nine.Mirror
#print Nine.Profile
#print Nine.first
#print Nine.mass
#print Nine.central
#print Nine.params
#print Nine.adjust
#print Nine.C
#print Nine.D
#print Nine.worst
#print Nine.corr
#print Nine.relevant
#print Nine.Tests
#print Nine.Usable
#print Nine.costs
#print Nine.minimaSet
#print Nine.encode
#print Nine.period
#print Nine.factor
#print Nine.Condition
#print Nine.Original
#print Nine.objectives
#print Nine.localMinima
#print Nine.leading
#print Nine.firstFormula
#print Nine.massFormula

#check @Nine.delta_add
#print axioms Nine.delta_add
#check @Nine.delta_succ
#print axioms Nine.delta_succ
#check @Nine.diff_sub
#print axioms Nine.diff_sub
#check @Nine.diff_smul
#print axioms Nine.diff_smul
#check @Nine.delta_sub
#print axioms Nine.delta_sub
#check @Nine.delta_smul
#print axioms Nine.delta_smul
#check @Nine.delta_neg
#print axioms Nine.delta_neg
#check @Nine.delta_sum
#print axioms Nine.delta_sum
#check @Nine.Cyclic.sub
#print axioms Nine.Cyclic.sub
#check @Nine.Cyclic.add
#print axioms Nine.Cyclic.add
#check @Nine.Cyclic.smul
#print axioms Nine.Cyclic.smul
#check @Nine.Cyclic.more
#print axioms Nine.Cyclic.more
#check @Nine.Cyclic.less
#print axioms Nine.Cyclic.less
#check @Nine.Cyclic.neg
#print axioms Nine.Cyclic.neg
#check @Nine.cyclic_zero
#print axioms Nine.cyclic_zero
#check @Nine.proj_diff
#print axioms Nine.proj_diff
#check @Nine.proj_delta
#print axioms Nine.proj_delta
#check @Nine.proj_sub
#print axioms Nine.proj_sub
#check @Nine.proj_sum
#print axioms Nine.proj_sum
#check @Nine.proj_smul
#print axioms Nine.proj_smul
#check @Nine.proj_neg
#print axioms Nine.proj_neg
#check @Nine.flat_iff
#print axioms Nine.flat_iff
#check @Nine.Flat.delta
#print axioms Nine.Flat.delta
#check @Nine.sum3_diff
#print axioms Nine.sum3_diff
#check @Nine.diff_inj
#print axioms Nine.diff_inj
#check @Nine.inject
#print axioms Nine.inject
#check @Nine.antidifference
#print axioms Nine.antidifference
#check @Nine.flat_power
#print axioms Nine.flat_power
#check @Nine.pack_flat
#print axioms Nine.pack_flat
#check @Nine.forward_flat
#print axioms Nine.forward_flat
#check @Nine.inverse_flat
#print axioms Nine.inverse_flat
#check @Nine.six
#print axioms Nine.six
#check @Nine.back
#print axioms Nine.back
#check @Nine.undo_six
#print axioms Nine.undo_six
#check @Nine.power_pos
#print axioms Nine.power_pos
#check @Nine.power_step
#print axioms Nine.power_step
#check @Nine.order_step
#print axioms Nine.order_step
#check @Nine.Layer.flat
#print axioms Nine.Layer.flat
#check @Nine.Layer.cyclic
#print axioms Nine.Layer.cyclic
#check @Nine.Layer.less
#print axioms Nine.Layer.less
#check @Nine.layer_step
#print axioms Nine.layer_step
#check @Nine.layer_many
#print axioms Nine.layer_many
#check @Nine.cyclic_flat
#print axioms Nine.cyclic_flat
#check @Nine.same_projection
#print axioms Nine.same_projection
#check @Nine.scale_layer
#print axioms Nine.scale_layer
#check @Nine.sgn_order
#print axioms Nine.sgn_order
#check @Nine.unit_step
#print axioms Nine.unit_step
#check @Nine.scale_step
#print axioms Nine.scale_step
#check @Nine.unit_pos
#print axioms Nine.unit_pos
#check @Nine.scale_pos
#print axioms Nine.scale_pos
#check @Nine.unit_large
#print axioms Nine.unit_large
#check @Nine.proj_band
#print axioms Nine.proj_band
#check @Nine.band_six
#print axioms Nine.band_six
#check @Nine.build_proj
#print axioms Nine.build_proj
#check @Nine.exchange
#print axioms Nine.exchange
#check @Nine.propagate
#print axioms Nine.propagate
#check @Nine.all_lifts
#print axioms Nine.all_lifts
#check @Nine.turn_sum
#print axioms Nine.turn_sum
#check @Nine.turn_mod
#print axioms Nine.turn_mod
#check @Nine.two_diff
#print axioms Nine.two_diff
#check @Nine.norm_three
#print axioms Nine.norm_three
#check @Nine.scale_eq
#print axioms Nine.scale_eq
#check @Nine.projection
#print axioms Nine.projection
#check @Nine.peak_le
#print axioms Nine.peak_le
#check @Nine.le_peak
#print axioms Nine.le_peak
#check @Nine.peak_neg
#print axioms Nine.peak_neg
#check @Nine.first_neg
#print axioms Nine.first_neg
#check @Nine.mass_neg
#print axioms Nine.mass_neg
#check @Nine.mass_parts
#print axioms Nine.mass_parts
#check @Nine.sum_abs3
#print axioms Nine.sum_abs3
#check @Nine.right_lower
#print axioms Nine.right_lower
#check @Nine.left_lower
#print axioms Nine.left_lower
#check @Nine.center_lower
#print axioms Nine.center_lower
#check @Nine.proj_total
#print axioms Nine.proj_total
#check @Nine.proj_peak
#print axioms Nine.proj_peak
#check @Nine.total_scaled
#print axioms Nine.total_scaled
#check @Nine.proj_first
#print axioms Nine.proj_first
#check @Nine.proj_mass
#print axioms Nine.proj_mass
#check @Nine.size_formula
#print axioms Nine.size_formula
#check @Nine.center_twice
#print axioms Nine.center_twice
#check @Nine.literal
#print axioms Nine.literal
#check @Nine.three_odd
#print axioms Nine.three_odd
#check @Nine.odd_mul
#print axioms Nine.odd_mul
#check @Nine.scale_odd
#print axioms Nine.scale_odd
#check @Nine.build_mod
#print axioms Nine.build_mod
#check @Nine.Profile.neg
#print axioms Nine.Profile.neg
#check @Nine.unit_parity
#print axioms Nine.unit_parity
#check @Nine.Profile.project_odd
#print axioms Nine.Profile.project_odd
#check @Nine.initial_unit
#print axioms Nine.initial_unit
#check @Nine.cheaper
#print axioms Nine.cheaper
#check @Nine.signs_odd
#print axioms Nine.signs_odd
#check @Nine.signs_even
#print axioms Nine.signs_even
#check @Nine.close_first
#print axioms Nine.close_first
#check @Nine.close_mass
#print axioms Nine.close_mass
#check @Nine.adjust_flat
#print axioms Nine.adjust_flat
#check @Nine.row_flat
#print axioms Nine.row_flat
#check @Nine.relevant_odd
#print axioms Nine.relevant_odd
#check @Nine.small_cost
#print axioms Nine.small_cost
#check @Nine.central_cost
#print axioms Nine.central_cost
#check @Nine.table_costs
#print axioms Nine.table_costs
#check @Nine.small_row
#print axioms Nine.small_row
#check @Nine.row_reflect
#print axioms Nine.row_reflect
#check @Nine.band_reflect
#print axioms Nine.band_reflect
#check @Nine.row_parity
#print axioms Nine.row_parity
#check @Nine.seeds
#print axioms Nine.seeds
#check @Nine.corrections
#print axioms Nine.corrections
#check @Nine.table_cyclic
#print axioms Nine.table_cyclic
#check @Nine.table_profile
#print axioms Nine.table_profile
#check @Nine.table_mirror
#print axioms Nine.table_mirror
#check @Nine.layer_three
#print axioms Nine.layer_three
#check @Nine.four_difference
#print axioms Nine.four_difference
#check @Nine.layer_nine
#print axioms Nine.layer_nine
#check @Nine.with_tests
#print axioms Nine.with_tests
#check @Nine.even_data
#print axioms Nine.even_data
#check @Nine.odd_data
#print axioms Nine.odd_data
#check @Nine.central_data
#print axioms Nine.central_data
#check @Nine.even_exclusion
#print axioms Nine.even_exclusion
#check @Nine.nonpositive
#print axioms Nine.nonpositive
#check @Nine.six_needed
#print axioms Nine.six_needed
#check @Nine.odd_exclusion
#print axioms Nine.odd_exclusion
#check @Nine.correction_min
#print axioms Nine.correction_min
#check @Nine.central_min
#print axioms Nine.central_min
#check @Nine.first_mono
#print axioms Nine.first_mono
#check @Nine.mass_mono
#print axioms Nine.mass_mono
#check @Nine.slot_value
#print axioms Nine.slot_value
#check @Nine.first_lower
#print axioms Nine.first_lower
#check @Nine.central_build
#print axioms Nine.central_build
#check @Nine.mass_lower
#print axioms Nine.mass_lower
#check @Nine.slopes
#print axioms Nine.slopes
#check @Nine.at_three
#print axioms Nine.at_three
#check @Nine.raise_bound
#print axioms Nine.raise_bound
#check @Nine.table_first
#print axioms Nine.table_first
#check @Nine.side_costs
#print axioms Nine.side_costs
#check @Nine.table_mass
#print axioms Nine.table_mass
#check @Nine.first_room
#print axioms Nine.first_room
#check @Nine.mass_room
#print axioms Nine.mass_room
#check @Nine.first_at_target
#print axioms Nine.first_at_target
#check @Nine.mass_at_target
#print axioms Nine.mass_at_target
#check @Nine.first_bound
#print axioms Nine.first_bound
#check @Nine.mass_bound
#print axioms Nine.mass_bound
#check @Nine.minima
#print axioms Nine.minima
#check @Nine.same_attainer
#print axioms Nine.same_attainer
#check @Nine.low_flat
#print axioms Nine.low_flat
#check @Nine.low_cyclic
#print axioms Nine.low_cyclic
#check @Nine.low_mirror
#print axioms Nine.low_mirror
#check @Nine.low_profile
#print axioms Nine.low_profile
#check @Nine.low_peak
#print axioms Nine.low_peak
#check @Nine.mass_first
#print axioms Nine.mass_first
#check @Nine.low_costs
#print axioms Nine.low_costs
#check @Nine.columns
#print axioms Nine.columns
#check @Nine.critical
#print axioms Nine.critical
#check @Nine.cover
#print axioms Nine.cover
#check @Nine.well_founded_costs
#print axioms Nine.well_founded_costs
#check @Nine.both_exist
#print axioms Nine.both_exist
#check @Nine.maximum_first
#print axioms Nine.maximum_first
#check @Nine.maximum_mass
#print axioms Nine.maximum_mass
#check @Nine.monic_period
#print axioms Nine.monic_period
#check @Nine.deg_period
#print axioms Nine.deg_period
#check @Nine.encode_degree
#print axioms Nine.encode_degree
#check @Nine.encode_coeff
#print axioms Nine.encode_coeff
#check @Nine.unique_mod
#print axioms Nine.unique_mod
#check @Nine.polynomial_row
#print axioms Nine.polynomial_row
#check @Nine.multiply_diff
#print axioms Nine.multiply_diff
#check @Nine.power_diff
#print axioms Nine.power_diff
#check @Nine.condition_iff
#print axioms Nine.condition_iff
#check @Nine.shift_diff
#print axioms Nine.shift_diff
#check @Nine.shift_undo
#print axioms Nine.shift_undo
#check @Nine.shift_back
#print axioms Nine.shift_back
#check @Nine.shift_reflect
#print axioms Nine.shift_reflect
#check @Nine.rotate_inverse
#print axioms Nine.rotate_inverse
#check @Nine.rotate_return
#print axioms Nine.rotate_return
#check @Nine.rotate_delta
#print axioms Nine.rotate_delta
#check @Nine.Cyclic.rotate
#print axioms Nine.Cyclic.rotate
#check @Nine.rotate_iff
#print axioms Nine.rotate_iff
#check @Nine.rotate_peak_le
#print axioms Nine.rotate_peak_le
#check @Nine.rotate_first
#print axioms Nine.rotate_first
#check @Nine.rotate_mass
#print axioms Nine.rotate_mass
#check @Nine.forall_shift
#print axioms Nine.forall_shift
#check @Nine.centered_parity
#print axioms Nine.centered_parity
#check @Nine.centered_mirror
#print axioms Nine.centered_mirror
#check @Nine.original_iff
#print axioms Nine.original_iff
#check @Nine.cost_equiv
#print axioms Nine.cost_equiv
#check @Nine.represents
#print axioms Nine.represents
#check @Nine.maxima_equiv
#print axioms Nine.maxima_equiv
#check @Nine.all_costs
#print axioms Nine.all_costs
#check @Nine.parsed
#print axioms Nine.parsed
#check @Nine.first_expanded
#print axioms Nine.first_expanded
#check @Nine.mass_expanded
#print axioms Nine.mass_expanded
#check @Nine.mass_six
#print axioms Nine.mass_six
#check @Nine.powers_mod_six
#print axioms Nine.powers_mod_six
#check @Nine.special_case
#print axioms Nine.special_case
#check @Nine.per_residue
#print axioms Nine.per_residue
#check @Nine.attained
#print axioms Nine.attained
#check @Nine.A9
#print axioms Nine.A9
#check @Nine.B9
#print axioms Nine.B9
#check @Nine.finite_terms
#print axioms Nine.finite_terms
