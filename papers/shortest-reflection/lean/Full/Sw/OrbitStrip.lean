import Sw.OrbitPair

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

def strip (d t : ℕ) := (t*d).divisors \ d.divisors

theorem strip_iff (pd : 0 < d) (pt : 1 < t) :
    e ∈ strip d t ↔ e ∣ t*d ∧ ¬ e ∣ d := by
  have : t*d ≠ 0 := (Nat.mul_pos (Nat.zero_lt_of_lt pt) pd).ne'
  rw [strip,mem_sdiff,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.1.1,fun v => h.2 ⟨v,pd.ne'⟩⟩
  exact fun h => ⟨⟨h.1,this⟩,fun v => h.2 v.1⟩

theorem strip_layer (pd : 0 < d) (pt : 1 < t) :
    ∏ e ∈ strip d t, phi e = layer t d := by
  have sub : d ∈ (t*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by simpa using Nat.mul_lt_mul_of_pos_right pt pd⟩
  apply mul_left_cancel₀ (nonzero_cycle pd)
  rw [layer_identity]
  exact X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ sub

theorem strip_norm (pd : 0 < d) (pt : 1 < t) :
    ∏ e ∈ strip d t, size d (phi e) = (t:ℝ)^d.totient := by
  rw [←prod_size,strip_layer pd pt]
  have h : ∀ ζ, IsPrimitiveRoot ζ d → aeval ζ (layer t d) = (t:ℂ) := by
    intro ζ z
    simp [layer,map_pow,aeval_X,pow_mul,z.pow_eq_one]
  rw [eval_eq pd h]
  simp

end Conjugates

end
end Shortest.Frequency
