import Sw.Series

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L k p j n G q : ℕ} {μ : ℕ → ℕ} {M : ℝ}

theorem combined (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L) (hp : Nat.Prime p)
    (eq : d = p^(j+1)) :
    (d:ℝ)*(below μ d + above μ L d) ≤ (d:ℝ)*((k:ℝ)*lg p / d.totient) +
      (2*(j:ℝ)+1)*M*(lg p)^2 := by
  have b := smaller a hd hp eq
  have u := larger a pm hd hp eq
  have l : lg d = ((j:ℝ)+1)*lg p := by
    conv => lhs; rw [eq,lg_pow,Nat.cast_add,Nat.cast_one]
  rw [l] at b
  have tp : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have z : M*(lg p)^2 / ((p:ℝ)-1) ≤ M*(lg p)^2 :=
    div_le_self (mul_nonneg pm (sq_nonneg _)) (by linarith)
  linarith

theorem outer_bill (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L)
    (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    below μ d + above μ L d ≤ ((k:ℝ)+2*M*lg L)*lg p/d.totient := by
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have pφ := Nat.totient_pos.mpr pd
  have dφ : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have l : ((j:ℝ)+1)*lg p ≤ lg L := by
    have z := lg_le (mem_band.mp hd).2
    rwa [eq,lg_pow,Nat.cast_add,Nat.cast_one] at z
  have h := mul_le_mul_of_nonneg_right
    (show (2*(j:ℝ)+1)*lg p ≤ 2*lg L by linarith [lg_pos p]) (mul_nonneg pm (lg_pos p))
  have g : (2*(j:ℝ)+1)*M*(lg p)^2 ≤ (d:ℝ)*(2*M*lg L*lg p/d.totient) := by
    calc
      _ ≤ 2*M*lg L*lg p := by linarith
      _ = (d.totient:ℝ)*(2*M*lg L*lg p/d.totient) :=
        (mul_div_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right dφ (by have := lg_pos L; have := lg_pos p; positivity)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pd : (0:ℝ)<d)
  rw [add_mul _ _ (lg p),add_div,mul_add (d:ℝ) _ (_ / _)]
  exact (combined a pm hd hp eq).trans (add_le_add le_rfl g)

end
end Shortest.Frequency
