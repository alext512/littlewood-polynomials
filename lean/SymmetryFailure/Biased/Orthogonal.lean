import Biased.Angles

namespace Biased
open Finset

/-! The entire finite Fourier sum is the exact integer indicator,
multiplied by the number of frequencies. -/

noncomputable section
variable {m k L : ℕ}

def char1 (L : ℕ) (d : ℤ) (a : Fin L) := cis (a.val * step L d)
def character (v : Fin k → ℤ) (a : Mode k L) := ∏ t, char1 L (v t) (a t)

theorem one_column (hl : 0 < L) {d : ℤ} (h : |d| < (L:ℤ)) :
    ∑ a : Fin L, char1 L d a = if d = 0 then (L:ℂ) else 0 := by
  split
  · rename_i e
    simp [e,char1,step]
  · rename_i e
    have geom := geom_sum_mul (cis (step L d)) L
    rw [cis_full hl,sub_self] at geom
    have z := (mul_eq_zero.mp geom).resolve_right (sub_ne_zero.mpr (cis_ne h e))
    simp only [char1,cis_nat]
    exact (Fin.sum_univ_eq_sum_range (fun j => cis (step L d)^j) L).trans z

theorem exact_zero (hl : 0 < L) {A : Table m k} (h : budget A L) (s : Sample m) :
    ∑ a : Mode k L, character (output A s) a =
      if ZeroEvent A s then (L:ℂ)^k else 0 := by
  unfold character
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin L)
    (fun t a => char1 L (output A s t) a)]
  simp only [one_column hl (output_lt h s _)]
  split
  · rename_i e
    simp [show ∀ t, output A s t = 0 from e]
  · rename_i e
    unfold ZeroEvent at e
    push_neg at e
    obtain ⟨t,ht⟩ := e
    exact prod_eq_zero (mem_univ t) (if_neg ht)

end

end Biased
