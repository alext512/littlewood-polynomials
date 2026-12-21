import Sw.ReverseDigits
import Sw.Arithmetic

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays

variable {p m k b n a s ρ d : ℕ} {z : Word}

theorem scalar_slot (d a : ℕ) (c : ℤ) (P : ℤ[X]) :
    slot d a (C c * P) = c * slot d a P := by
  induction P using Polynomial.induction_on' with
  | add g l ih1 ih2 => rw [mul_add,map_add,map_add,ih1,ih2,mul_add]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial,←mul_assoc,← map_mul,read_term,read_term]
    split <;> simp

theorem layer_slot (n : ℕ) (hd : 0 < d) (hi : a < d) :
    slot d a (layer n 1) = size n d a := by
  have eq : layer n 1 = poly n (fun _ => 1) := by simp [layer,poly,Obstruction.polynomial]
  rw [eq,slot_weight,Reflection.weight,sum_const,nsmul_eq_mul,mul_one]
  rw [size_split n hd hi]
  have c := Reflection.count_periods (Nat.mod_lt n hd).le hi (n/d)
  rw [Nat.mod_add_div,add_comm] at c
  rw [c]

theorem compatible (hd : 0 < d) {S : ℤ[X]}
    (h : ∀ i < d, slot d i S%2 = (size n d i:ℤ)%2) :
    Compatible n d S := by
  let w := fun i => (slot d i S-(size n d i:ℤ))/2
  refine ⟨poly d w, (cyclotomic.dvd_X_pow_sub_one d ℤ).trans ((cycle_iff hd).mpr ?_)⟩
  intro i hi
  rw [map_sub,map_sub,scalar_slot,direct_slot w hi,layer_slot n hd hi]
  unfold w
  have := h i hi
  omega

theorem cycle_scale (n : ℕ) (f : Word) (c : ℤ) :
    C c * poly n f = poly n (fun i => c*f i) := by
  simp only [poly,Obstruction.polynomial,mul_sum,←mul_assoc,←map_mul]

theorem compatible_scaled (hd : 0 < d) (odd : Odd a)
    (h : ∀ i < d, z i%2 = (size n d i:ℤ)%2) :
    Compatible n d (C (a:ℤ)*poly d z) := by
  apply compatible hd
  intro i hi
  rw [scalar_slot,direct_slot z hi,Int.mul_emod,show (a:ℤ)%2=1 by exact_mod_cast Nat.odd_iff.mp odd,
     one_mul,Int.emod_emod,h i hi]

end
end Shortest.Frequency
