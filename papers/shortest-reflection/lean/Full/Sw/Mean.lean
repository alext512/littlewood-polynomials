import Mathlib.Analysis.MeanInequalities

namespace Shortest.Edge
open Finset

theorem agm {s : Finset ℕ} (f : ℕ → ℝ) (hs : 0 < s.card)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (s.card:ℝ)^s.card * (∏ i ∈ s, f i) ≤ (∑ i ∈ s, f i)^s.card := by
  have pos : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) f
    (fun _ _ => le_rfl.trans zero_le_one) (by simpa using pos) hf
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  have prod0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg hf
  exact (by
    have H := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg prod0 _) pos.le) ((le_div_iff₀ pos).mp h) s.card
    rw [mul_pow,Real.rpow_inv_natCast_pow prod0 hs.ne',mul_comm] at H
    exact H)

end Shortest.Edge
