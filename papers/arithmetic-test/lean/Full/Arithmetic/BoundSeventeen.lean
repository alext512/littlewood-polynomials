import Arithmetic.StencilSquare
import Arithmetic.LemmaTwo

/-! Uniform version of (17) on the manuscript grid. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial
noncomputable section

variable {m n k : ℕ} {a : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}

theorem square_budget (hm : Regular m) (hm' : 32768 ≤ m)
    (hs : Roster m k (retained m k a)) (hn : InBlock m n)
    (he : ∑ i ∈ range n, (u i)^2 ≤ 4 * modeCost m k (retained m k a) / (delta m a / 16)) :
    4 * (ceiling m:ℝ)^3 / n * ∑ i ∈ range n, (u i)^2 ≤
      scale m^150 * (block m:ℝ)^(-a-eps m) := by
  have hd := delta_pos m a
  have hb : (0:ℝ) < block m := by exact_mod_cast block_pos m
  have hn' : (block m:ℝ) ≤ n := by exact_mod_cast hn.1
  have hw : (ceiling m:ℝ) ≤ (m:ℝ)^14 := by exact_mod_cast (ceiling_bounds hm').2
  have hz : (16:ℝ) ≤ m := by exact_mod_cast (by omega : 16 ≤ m)
  have hc : (m:ℝ) ≤ (scale m)^2 := by nlinarith [scale_half m]
  have hx : ∑ i ∈ range n, (u i)^2 ≤ 4 * (m:ℝ)^32 / delta m a := by
    refine he.trans ?_
    rw [div_le_div_iff₀ (by positivity) hd]
    have h := modeCost_bound hm hs
    unfold energyBound at h
    linarith [mul_le_mul_of_nonneg_right h hd.le]
  have hy : 1 / ((block m:ℝ)*delta m a) = (block m:ℝ)^(-a-eps m) := by
    rw [mul_comm (block m:ℝ),delta,← Real.rpow_add_one hb.ne',one_div,← Real.rpow_neg hb.le]
    congr 1
    ring
  calc
    _ ≤ 4 * ((m:ℝ)^14)^3 / (block m:ℝ) * (4 * (m:ℝ)^32 / delta m a) := by gcongr
    _ = 16 * (m:ℝ)^74 * (1 / ((block m:ℝ) * delta m a)) := by ring
    _ ≤ (m:ℝ)^75 * (1 / ((block m:ℝ) * delta m a)) := by
      rw [pow_succ' (m:ℝ) 74]
      gcongr
    _ ≤ _ := by
      rw [hy,show scale m^150 = ((scale m)^2)^75 by ring]
      gcongr

theorem seventeen :
    ∀ᶠ m : ℕ in atTop, ∀ n k, InBlock m n → 0 < k → k ≤ cap m →
      ∀ a, Allowed m a → ∀ (u B : ℕ → ℝ) (g : ℕ → ℤ),
      BaseSpan m n k (retained m k a) B → (∀ i < n, u i = B i + (g i:ℝ)) →
      (∀ i < n, |u i| ≤ 1/2) →
      ∑ i ∈ range n, (u i)^2 ≤ 4 * modeCost m k (retained m k a) / (delta m a / 16) →
      ∀ x < n, (u x)^2 ≤ (4 * (ceiling m:ℝ)^3 / n) * ∑ i ∈ range n, (u i)^2 ∧
        (4 * (ceiling m:ℝ)^3 / n) * ∑ i ∈ range n, (u i)^2 ≤
          scale m^150 * (block m:ℝ)^(-a-eps m) := by
  filter_upwards [regular_eventually,eventually_ge_atTop 32768] with m hm hm'
  intro n k hn hk0 hk a ha u B g hB hu hu' he x hx
  have hs := ordinary_roster hm.room hk0 hk ha.1 (ha.2.trans (by norm_num))
  obtain ⟨A,hA,hc⟩ := find_short hm hm' hs ha
  have hh : Recurs n ((basePoly m k a).map toReal) (u - Symmetry.liftZ g) := by
    refine ((base_span_iff hs B).mp hB).congr ?_
    intro i hi
    change B i = u i - (g i:ℝ)
    rw [hu i hi,add_sub_cancel_right]
  exact ⟨square_estimate hA hc hh (base_monic hm.room hk ha) (base_reverse hm.room hk a)
    hu' ((Nat.zero_le _).trans_lt (ceiling_bounds hm').1) hx,
    square_budget hm hm' hs hn he⟩

end
end Arithmetic.Grid
