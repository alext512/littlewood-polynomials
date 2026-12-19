import Interpolation.Dyadic
import Interpolation.Parity
import Interpolation.Roots
import Interpolation.Units
import Interpolation.Local
import Interpolation.Profile
import Interpolation.Power
import Interpolation.Residue
import Interpolation.Combine
import Interpolation.Phase
import Interpolation.Moments
import Interpolation.Span
import Interpolation.Conclusion

#print Interpolation.phi
#print Interpolation.J
#print Interpolation.red
#print Interpolation.Plan
#print Interpolation.Plan.n
#print Interpolation.Plan.Q
#print Interpolation.Plan.weight
#print Interpolation.Plan.Fits
#print Interpolation.Modulus
#print Interpolation.Res
#print Interpolation.reduce
#print Interpolation.root
#print Interpolation.Plan.q
#print Interpolation.Plan.b
#print Interpolation.ceiling
#print Interpolation.Plan.exponent
#print Interpolation.Plan.Y
#print Interpolation.External
#print Interpolation.Plan.Good
#print Interpolation.pair
#print Interpolation.Phase
#print Interpolation.Matches
#print Interpolation.weighted
#print Interpolation.Represented
#print Interpolation.Plan.Column
#print Interpolation.Plan.Test

#check @Interpolation.odd_pos
#print axioms Interpolation.odd_pos
#check @Interpolation.odd_of_factor
#print axioms Interpolation.odd_of_factor
#check @Interpolation.split
#print axioms Interpolation.split
#check @Interpolation.separate
#print axioms Interpolation.separate
#check @Interpolation.layer
#print axioms Interpolation.layer
#check @Interpolation.power_two
#print axioms Interpolation.power_two
#check @Interpolation.red_phi
#print axioms Interpolation.red_phi
#check @Interpolation.red_J
#print axioms Interpolation.red_J
#check @Interpolation.red_zero
#print axioms Interpolation.red_zero
#check @Interpolation.red_eq
#print axioms Interpolation.red_eq
#check @Interpolation.red_surjective
#print axioms Interpolation.red_surjective
#check @Interpolation.Plan.has_one
#print axioms Interpolation.Plan.has_one
#check @Interpolation.Plan.red_Q
#print axioms Interpolation.Plan.red_Q
#check @Interpolation.Plan.full
#print axioms Interpolation.Plan.full
#check @Interpolation.Plan.allowance
#print axioms Interpolation.Plan.allowance
#check @Interpolation.Plan.parity
#print axioms Interpolation.Plan.parity
#check @Interpolation.Plan.lift
#print axioms Interpolation.Plan.lift
#check @Interpolation.vanishing
#print axioms Interpolation.vanishing
#check @Interpolation.same
#print axioms Interpolation.same
#check @Interpolation.onto
#print axioms Interpolation.onto
#check @Interpolation.domain
#print axioms Interpolation.domain
#check @Interpolation.characteristic
#print axioms Interpolation.characteristic
#check @Interpolation.hom_value
#print axioms Interpolation.hom_value
#check @Interpolation.value
#print axioms Interpolation.value
#check @Interpolation.primitive
#print axioms Interpolation.primitive
#check @Interpolation.at_primitive
#print axioms Interpolation.at_primitive
#check @Interpolation.gcd_factor
#print axioms Interpolation.gcd_factor
#check @Interpolation.unit_value
#print axioms Interpolation.unit_value
#check @Interpolation.coprime
#print axioms Interpolation.coprime
#check @Interpolation.by_prime
#print axioms Interpolation.by_prime
#check @Interpolation.iterate_power
#print axioms Interpolation.iterate_power
#check @Interpolation.difference
#print axioms Interpolation.difference
#check @Interpolation.lower_power
#print axioms Interpolation.lower_power
#check @Interpolation.lower
#print axioms Interpolation.lower
#check @Interpolation.prime_value
#print axioms Interpolation.prime_value
#check @Interpolation.Plan.b_formula
#print axioms Interpolation.Plan.b_formula
#check @Interpolation.Plan.q_pos
#print axioms Interpolation.Plan.q_pos
#check @Interpolation.Plan.q_gt
#print axioms Interpolation.Plan.q_gt
#check @Interpolation.Plan.odd_coprime
#print axioms Interpolation.Plan.odd_coprime
#check @Interpolation.Plan.first_missing
#print axioms Interpolation.Plan.first_missing
#check @Interpolation.Plan.present
#print axioms Interpolation.Plan.present
#check @Interpolation.Plan.missing
#print axioms Interpolation.Plan.missing
#check @Interpolation.Plan.even_unit
#print axioms Interpolation.Plan.even_unit
#check @Interpolation.Plan.other_unit
#print axioms Interpolation.Plan.other_unit
#check @Interpolation.prod_one
#print axioms Interpolation.prod_one
#check @Interpolation.ceiling_iff
#print axioms Interpolation.ceiling_iff
#check @Interpolation.Plan.split_Q
#print axioms Interpolation.Plan.split_Q
#check @Interpolation.Plan.local_dvd
#print axioms Interpolation.Plan.local_dvd
#check @Interpolation.Plan.pays
#print axioms Interpolation.Plan.pays
#check @Interpolation.periodic
#print axioms Interpolation.periodic
#check @Interpolation.odd_cast
#print axioms Interpolation.odd_cast
#check @Interpolation.two_coprime
#print axioms Interpolation.two_coprime
#check @Interpolation.odd_power
#print axioms Interpolation.odd_power
#check @Interpolation.Plan.prescribed
#print axioms Interpolation.Plan.prescribed
#check @Interpolation.Plan.correction
#print axioms Interpolation.Plan.correction
#check @Interpolation.Plan.join
#print axioms Interpolation.Plan.join
#check @Interpolation.Plan.interpolate
#print axioms Interpolation.Plan.interpolate
#check @Interpolation.Plan.all_roots
#print axioms Interpolation.Plan.all_roots
#check @Interpolation.support_pair
#print axioms Interpolation.support_pair
#check @Interpolation.mono_pair
#print axioms Interpolation.mono_pair
#check @Interpolation.one_pair
#print axioms Interpolation.one_pair
#check @Interpolation.pair_J
#print axioms Interpolation.pair_J
#check @Interpolation.pair_add
#print axioms Interpolation.pair_add
#check @Interpolation.pair_sub
#print axioms Interpolation.pair_sub
#check @Interpolation.pair_scale
#print axioms Interpolation.pair_scale
#check @Interpolation.pair_cast
#print axioms Interpolation.pair_cast
#check @Interpolation.integral_pair
#print axioms Interpolation.integral_pair
#check @Interpolation.phase
#print axioms Interpolation.phase
#check @Interpolation.apply_mono
#print axioms Interpolation.apply_mono
#check @Interpolation.apply_pair
#print axioms Interpolation.apply_pair
#check @Interpolation.shift
#print axioms Interpolation.shift
#check @Interpolation.smaller
#print axioms Interpolation.smaller
#check @Interpolation.weighted_zero
#print axioms Interpolation.weighted_zero
#check @Interpolation.weighted_pair
#print axioms Interpolation.weighted_pair
#check @Interpolation.internal_pair
#print axioms Interpolation.internal_pair
#check @Interpolation.expand_left
#print axioms Interpolation.expand_left
#check @Interpolation.expand_right
#print axioms Interpolation.expand_right
#check @Interpolation.from_span
#print axioms Interpolation.from_span
#check @Interpolation.Plan.internal
#print axioms Interpolation.Plan.internal
#check @Interpolation.Plan.real_zero
#print axioms Interpolation.Plan.real_zero
#check @Interpolation.Plan.column_value
#print axioms Interpolation.Plan.column_value
#check @Interpolation.Plan.solve
#print axioms Interpolation.Plan.solve
