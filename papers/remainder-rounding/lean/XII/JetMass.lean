import XII.JetColumn
import XII.FrameSpace

/-! The loss from Legendre coefficients and Taylor conversion is exp of at most 12r log r. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q r : ℕ} {a ε : ℝ}

theorem mass_pos (r : ℕ) : 0 < jetMass r := by
  have hh := Nat.factorial_pos (r+1)
  unfold jetMass legMass pairMass
  positivity

theorem mass_log (hr : 8 ≤ r) : Real.log (jetMass r) ≤ 12*r*Real.log r := by
  have hh : (8:ℝ) ≤ r := by exact_mod_cast hr
  have ht := Nat.factorial_pos (r+1)
  have he (x : ℝ) (hx : 0 < x) (hu : x ≤ (r:ℝ)^2) :
      Real.log x ≤ 2*Real.log r := by
    have := Real.log_le_log hx hu
    rwa [Real.log_pow,Nat.cast_ofNat] at this
  have hp := he ((r:ℝ)+2) (by positivity) (by nlinarith only [hh])
  have hs := he (2*(r:ℝ)+3) (by positivity) (by nlinarith only [hh])
  have hw := he ((r:ℝ)+1) (by positivity) (by nlinarith only [hh])
  have hf := factorial_log (le_refl (r+1))
  rw [Nat.cast_succ] at hf
  have h8 := Real.log_le_log (by norm_num : (0:ℝ) < 8) hh
  have hu := Real.log_natCast_nonneg r
  unfold jetMass legMass pairMass
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
  linarith only [hp,hs,hf,mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (r:ℝ)+1),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (r:ℝ)+1),
    mul_le_mul_of_nonneg_right hh hu,hu]

theorem mass_small (h : Family P Q) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, Real.log (jetMass r) + a*r ≤ ε * Real.log (sites P Q r) := by
  filter_upwards [h.linear_small a (half_pos he),
    eventually_log_small 12 (half_pos (half_pos he)) 1,eventually_ge_atTop 8] with r hl hh hr
  rw [pow_one] at hh
  linarith only [hl,mass_log hr,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left (h.quadratic r) he.le]

def decay (n : ℕ) (c : ℝ) := Real.exp (-c*Real.log n)

theorem decay_amplitude (n : ℕ) : decay n (1/4) = amplitude n := by
  unfold decay amplitude
  congr 1
  ring

theorem decay_anti (n : ℕ) {x y : ℝ} (h : x ≤ y) : decay n y ≤ decay n x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.log_natCast_nonneg n))

theorem jet_decay {n k : ℕ} (hn : 0 < n)
    (hs : score k Q ≤ ((r:ℝ)+1/2)*Real.log n)
    (hm : Real.log (jetMass r) + a*r ≤ ε * Real.log n) :
    jetMass r * Real.exp (score k Q + a*r) / (n:ℝ)^(r+1) ≤ decay n (1/2-ε) := by
  have hp := mass_pos r
  rw [decay,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity),
    Real.log_pow,Nat.cast_succ,Real.log_exp,Real.log_exp]
  linarith only [hs,hm]

end
end XII.Frame
