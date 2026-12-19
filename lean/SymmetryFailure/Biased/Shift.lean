import Biased.Rotation

namespace Biased
open Finset

/-! The integer adjustment in the parity test is shared by both signs. -/

noncomputable section
open Real

theorem flip_integer (g : ℤ) : cis (π*g) = cis (-(π*g)) := by
  calc
    _ = cis (2*π*g + -(π*g)) := by congr 1; ring
    _ = _ := by rw [cis_add,cis_turn,one_mul]

theorem basis_shift (p : ℝ) (g : ℤ) (b : Bool) :
    cis (sign b * (π*p)) =
      cis (-(π*g)) * cis (sign b * (π*(p+g))) := by
  cases b
  · rw [← flip_integer,← cis_add]
    congr 1
    simp [sign]
    ring
  · rw [← cis_add]
    congr 1
    simp [sign]
    ring

theorem factor_shift (p w : ℝ) (g : ℤ) :
    factor w (π*p) = cis (-(π*g)) * factor w (π*(p+g)) := by
  rw [factor,factor,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [basis_shift p g b]
  ring

theorem take_phase (p w : ℝ) (g : ℤ) :
    factor w (π*p) = cis (π*(w*(p+g)-g)) * centered w (π*(p+g)) := by
  rw [factor_shift p w g,centered,← mul_assoc,← cis_add,
    show π*(w*(p+g)-g) + -(w*(π*(p+g))) = -(π*g) by ring]

variable {m k L : ℕ}

theorem extract_phase {A : Table m k} {a : Mode k L} {w : Bias m}
    {g : Rounding m k L} (h : Tested w (residual A g a) (g a)) :
    transform A w a = ∏ j, centered (w j) (π * residual A g a j) := by
  let f (j : Fin m) := π*(w j*residual A g a j-g a j)
  obtain ⟨z,hz⟩ := h.even
  have t : ∑ j, f j = 2*π*z := by
    unfold f
    rw [← mul_sum,sum_sub_distrib,hz]
    ring
  calc
    _ = ∏ j, cis (f j)*centered (w j) (π * residual A g a j) :=
      prod_congr rfl (fun j _ => take_phase (phaseRow A a j) (w j) (g a j))
    _ = _ := by rw [prod_mul_distrib,← cis_sum,t,cis_turn,one_mul]

end

end Biased
