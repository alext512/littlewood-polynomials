import Sw.OrbitStripProd

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem large_quotient (pd : 0 < d) (pt : 1 < t) :
    size d (phi (t*d)) = (toll t:ℝ)^d.totient := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have tp := Nat.zero_lt_of_lt pt
    let s := t.divisors.erase 1
    have self : t ∈ s := mem_erase.mpr ⟨pt.ne',Nat.mem_divisors.mpr ⟨dvd_rfl,tp.ne'⟩⟩
    have initial : ∏ b ∈ s, size d (phi (b*d)) = ∏ b ∈ s, (toll b:ℝ)^d.totient := by
      rw [prod_pow,←Nat.cast_prod]
      unfold s
      rw [strip_product pd pt,toll_prod tp]
    have rest : ∏ b ∈ s.erase t, size d (phi (b*d)) =
        ∏ b ∈ s.erase t, (toll b:ℝ)^d.totient := by
      refine prod_congr rfl fun b hb => ih b ?_ (large_divisor (mem_erase.mp hb).2)
      exact lt_of_le_of_ne (Nat.le_of_dvd tp
        (Nat.mem_divisors.mp (mem_erase.mp (mem_erase.mp hb).2).2).1) (mem_erase.mp hb).1
    rw [← mul_prod_erase s _ self,←mul_prod_erase s (fun b => (toll b:ℝ)^d.totient) self,rest] at initial
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun b hb =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (toll_pos (large_divisor (mem_erase.mp hb).2)).ne')) initial

theorem upper_side (pd : 0 < d) (pe : 0 < e) (h : d ∣ e) (ne : d ≠ e) :
    size d (phi e) = (toll (e/d):ℝ)^d.totient := by
  have eq := Nat.div_mul_cancel h
  have l : 1 < e/d := by
    by_contra! h'
    have g := Nat.mul_le_mul_right d h'
    rw [eq,one_mul] at g
    exact ne (le_antisymm (Nat.le_of_dvd pe h) g)
  simpa only [eq] using large_quotient pd l

theorem lower_side (pd : 0 < d) (pe : 0 < e) (h : e ∣ d) (ne : e ≠ d) :
    size d (phi e) = (toll (d/e):ℝ)^e.totient :=
  (swap pd pe).trans (upper_side pe pd h ne)

end Conjugates

end
end Shortest.Frequency
