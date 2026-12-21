import Margin.Upper

noncomputable section

open Finset

namespace Margin

variable {ι : Type*} [Fintype ι] {P : ι → Column} {n b N : ℕ} {u h : ℕ → ℝ} {K : ℝ}

/-- The endpoint estimate from §15. K is the supplied Gram constant. -/
def Endpoint (b : ℕ) (K : ℝ) (P : ι → Column) (h : ℕ → ℝ) : Prop :=
  constants P ≤ K * (leftMass b h / (b : ℝ))

def gain (N b : ℕ) (K : ℝ) := rho N b / (1 + K * logFactor N)

theorem gain_bounds (n : ℕ) (hb : 0 < b) (hK : 0 < K) :
    0 < gain (width n b) b K ∧ gain (width n b) b K ≤ 1 := by
  have hp := rho_pos (width_pos n hb) hb
  have hlog := logFactor_pos (width_pos n hb)
  have he : 1 ≤ 1 + K * logFactor (width n b) := le_add_of_nonneg_right (by positivity)
  exact ⟨div_pos hp (by positivity), (div_le_self hp.le he).trans (rho_le n hb)⟩

theorem Endpoint.budget (e : Endpoint b K P h) (hb : 0 < b) (hK : 0 < K)
    (hu : ∀ j < n, |u j| ≤ 1) :
    rho (width n b) b * constants P ≤ K * loss (width n b) (pad n b u) h := by
  have hn : (0 : ℝ) < width n b := by exact_mod_cast width_pos n hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ rho (width n b) b * (K * (leftMass b h / (b : ℝ))) :=
      mul_le_mul_of_nonneg_left e (rho_pos (width_pos n hb) hb).le
    _ = K * (leftMass b h / (width n b : ℝ)) := by
      unfold rho
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' hn).mpr (left_budget h hb hu)) hK.le

/-- Linear inward margin with the endpoint cost kept explicit. -/
theorem linear_margin (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (hl : ∀ i, Lower n u (P i)) (hr : Represents (width n b) P h)
    (hh : Normalized (width n b) h) (hK : 0 < K) (e : Endpoint b K P h) :
    gain (width n b) b K ≤ loss (width n b) (pad n b u) h := by
  have hp := rho_pos (width_pos n hb) hb
  have hlog := logFactor_pos (width_pos n hb)
  have up := mul_le_mul_of_nonneg_left (weighted_upper hb hu hl hr) hp.le
  have en := mul_le_mul_of_nonneg_left (e.budget hb hK hu) hlog.le
  rw [gain, div_le_iff₀ (by positivity)]
  linarith only [weighted_lower hb hu hh, up, en]

/-- Equation (37) for any supplied majorant A, for example M^C. -/
theorem eq37 (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (hl : ∀ i, Lower n u (P i)) (hr : Represents (width n b) P h)
    (hh : Normalized (width n b) h) (hK : 0 < K) (e : Endpoint b K P h)
    {A : ℝ} (ha : 1 + K * logFactor (width n b) ≤ A) :
    rho (width n b) b / A ≤ loss (width n b) (pad n b u) h := by
  have hlog := logFactor_pos (width_pos n hb)
  exact le_trans (div_le_div_of_nonneg_left (rho_pos (width_pos n hb) hb).le
    (by positivity) ha) (linear_margin hb hu hl hr hh hK e)

/-- Support inequality at the padded target for each normalized real functional. -/
theorem support (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (hl : ∀ i, Lower n u (P i)) (hr : Represents (width n b) P h)
    (hh : Normalized (width n b) h) (hK : 0 < K) (e : Endpoint b K P h) :
    (∑ j ∈ range (width n b), pad n b u j * h j) ≤
      (1 - gain (width n b) b K) * ∑ j ∈ range (width n b), |h j| := by
  have hn : (0 : ℝ) < width n b := by exact_mod_cast width_pos n hb
  have he := (le_div_iff₀ hn).mp (linear_margin hb hu hl hr hh hK e)
  simp only [cost, sum_sub_distrib] at he
  unfold Normalized at hh
  rw [hh] at he ⊢
  linarith only [he]

end Margin
