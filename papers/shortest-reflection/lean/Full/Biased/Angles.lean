import Biased.Model

namespace Biased
open Finset

/-! The complex character at a real angle. -/

noncomputable section
open Real

def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
def step (L : ℕ) (d : ℤ) := (2 * π / L) * d

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _
@[simp] theorem cis_im (x : ℝ) : (cis x).im = sin x := Complex.exp_ofReal_mul_I_im _
@[simp] theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_nat (n : ℕ) (x : ℝ) : cis (n*x) = cis x^n := by
  simp [cis,mul_assoc,Complex.exp_nat_mul]

theorem cis_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    cis (∑ i ∈ s, f i) = ∏ i ∈ s, cis (f i) := by
  simp only [cis,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem cis_turn (d : ℤ) : cis (2*π*d) = 1 := by
  rw [cis]
  convert Complex.exp_int_mul_two_pi_mul_I d using 2
  push_cast
  ring

theorem cis_full {L : ℕ} (h : 0 < L) (d : ℤ) : cis (step L d)^L = 1 := by
  rw [← cis_nat,step,show (L:ℝ)*(2*π/L*d) = 2*π*d by
    have := (by positivity : (L:ℝ) ≠ 0)
    field_simp]
  exact cis_turn d

theorem cis_integer {x : ℝ} (h : cis x = 1) : ∃ n : ℤ, x = 2*π*n := by
  obtain ⟨n,t⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n,?_⟩
  have a := congrArg Complex.im t
  simp at a
  linarith

theorem cis_ne {L : ℕ} {d : ℤ} (h : |d| < (L:ℤ)) (e : d ≠ 0) : cis (step L d) ≠ 1 := by
  intro t
  obtain ⟨n,b⟩ := cis_integer t
  have hl : 0 < L := by have := abs_nonneg d; omega
  have dreal : (d:ℝ) = (L:ℝ)*n := by
    unfold step at b
    have hp := Real.pi_pos
    have hv : (L:ℝ) ≠ 0 := by positivity
    field_simp at b
    apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
    linarith
  have dmul : d = (L:ℤ)*n := by exact_mod_cast dreal
  exact e (Int.eq_zero_of_abs_lt_dvd ⟨n,dmul⟩ h)

end

end Biased
