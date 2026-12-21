import Arithmetic.BitCenter
import Arithmetic.Width
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Lemma 1 with the stated frequency count and strict probability bound.
The hypotheses on the integer table are explicit to allow both site sets. -/
namespace Arithmetic.LocalFourier
open Finset Biased Real
noncomputable section

def size (r Q : ℕ) : ℝ := 1 + r * logb 2 Q
def modulus (m k : ℕ) := 2 ^ ((k + 3) * (m + 2))

variable {n r Q m k : ℕ} {A : Biased.Table n r} {H : Fin n → ℤ} {w : Bias n}
variable {δ : ℝ}

theorem size_ge (r : ℕ) (hq : 0 < Q) : 1 + r * log (Q:ℝ) ≤ size r Q := by
  have h : 0 ≤ log (Q:ℝ) := log_nonneg (by exact_mod_cast hq)
  have he : log (Q:ℝ) ≤ logb 2 Q := by
    rw [logb,le_div_iff₀ (log_pos (by norm_num))]
    exact mul_le_of_le_one_right h (by linarith [log_two_lt_d9])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r))

theorem size_one (r : ℕ) (hq : 0 < Q) : 1 ≤ size r Q :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r)
    (log_nonneg (by exact_mod_cast hq)))) (size_ge r hq)

theorem tail_cost (r : ℕ) (hq : 0 < Q) : (Q:ℝ)^r * exp (-size r Q) < 1/2 := by
  have hp : (0:ℝ) < Q := by positivity
  calc
    _ = exp (r * log (Q:ℝ) + -size r Q) := by
      rw [exp_add,exp_nat_mul,exp_log hp]
    _ < exp (-log 2) := exp_lt_exp.mpr (by linarith [size_ge r hq,log_two_lt_d9])
    _ = _ := by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]

theorem frequency_size (r : ℕ) (hq : 0 < Q) :
    (2:ℝ)^(size r Q) = 2 * (Q:ℝ)^r := by
  rw [size,rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,mul_comm (r:ℝ),
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),rpow_logb (by norm_num) (by norm_num)
    (by positivity)]

theorem probability (hq : 0 < Q) (hl : budget A Q) (hodd : ∀ j, Odd (H j))
    (hm : Matches A H w) (hδ : 0 < δ) (hw : ∀ j, |w j| ≤ 1 - 2*δ)
    (hc : CloseRows Q (size r Q) δ A H w) :
    (2:ℝ)^(-size r Q) < ∑ s ∈ Fourier.hits A H, weight w s := by
  have hb : bounded w := fun j => (hw j).trans (sub_le_self _ (by positivity))
  have hs := total hq (size_one r hq) hδ hw hodd hc
  rw [real_inversion hq hl hodd hb hm] at hs
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),frequency_size r hq]
  refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ (Q:ℝ)^r by positivity)
  have hh : (2 * (Q:ℝ)^r)⁻¹ * (Q:ℝ)^r = 1/2 := by
    have := (by positivity : (0:ℝ) < Q)
    field_simp; ring
  rw [hh]
  linarith [tail_cost r hq]

theorem modulus_pos (m k : ℕ) : 0 < modulus m k := by
  unfold modulus
  positivity

theorem size_eq (m k r : ℕ) :
    size r (modulus m k) = 1 + (r:ℝ) * ((k:ℝ)+3) * ((m:ℝ)+2) := by
  unfold size modulus
  push_cast
  rw [logb_pow,logb,div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  push_cast
  ring

theorem budget_lt {l : ℕ} (hn : InBlock m n) (A : Biased.Table l r)
    (h : ∀ t, ∑ j, |A j t| ≤ (n:ℤ)^(k+1)) : budget A (modulus m k) := by
  have hn' : n ≤ 2 ^ (m+1) := by rw [pow_succ,mul_comm]; exact hn.2.le
  have hh : n ^ (k+1) < modulus m k := by
    refine (Nat.pow_le_pow_left hn' _).trans_lt ?_
    rw [← pow_mul,modulus]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  intro t
  exact (h t).trans_lt (by exact_mod_cast hh)

theorem lemma_one {l : ℕ} {a : ℝ} {T : Biased.Table l r} {x : Fin l → ℤ} {v : Bias l}
    (hn : InBlock m n) (h : ∀ t, ∑ j, |T j t| ≤ (n:ℤ)^(k+1))
    (hodd : ∀ j, Odd (x j)) (hm : Matches T x v)
    (hw : ∀ j, |v j| ≤ 1 - 2 * (delta m a / 16))
    (hc : CloseRows (modulus m k) (size r (modulus m k)) (delta m a / 16) T x v) :
    (2:ℝ)^(-size r (modulus m k)) < ∑ s ∈ Fourier.hits T x, weight v s :=
  probability (modulus_pos m k) (budget_lt hn T h) hodd hm
    (div_pos (delta_pos m a) (by norm_num)) hw hc

end
end Arithmetic.LocalFourier
