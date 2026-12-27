import LocalXII.NoString
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

variable {L t : ℝ}

theorem log_cost (hk : 0 < k) (pL : 1 ≤ Real.log L) (big : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1) (size : (k:ℝ) ≤ t^2*(L / Real.log L)^2) :
    vanCost k ≤ (3*t)*L := by
  have pos : 0 < L := zero_lt_one.trans_le big
  have q : 0 < Real.log L := zero_lt_one.trans_le pL
  have bound : (k:ℝ) ≤ L^2 := by
    refine size.trans ?_
    rw [← mul_pow]
    have div := div_le_self pos.le pL
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_left (by positivity) ht').trans div) _
  have x := Real.log_le_log (by positivity : 0 < (2:ℝ)*k)
    (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : L^2 ≠ 0),Real.log_pow] at x
  have y := Real.sqrt_le_sqrt size
  rw [← mul_pow,Real.sqrt_sq (by positivity)] at y
  have near : Real.log (2*k:ℝ) ≤ 3 * Real.log L := by
    push_cast at x
    linarith [Real.log_two_lt_d9]
  calc
    vanCost k ≤ t*(L/Real.log L)*(3*Real.log L) :=
      mul_le_mul y near (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*k by omega))) (by positivity)
    _ = _ := by field_simp; ring

theorem threshold_cost (pe : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → 1 ≤ Real.log L →
      ∀ k : ℕ, 0 < k → (k:ℝ) ≤ c*(L / Real.log L)^2 → vanCost k ≤ ε*L := by
  let t := min 1 (ε/3)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t^2,by positivity,?_⟩
  intro L hL hp k hk h
  exact (log_cost hk hp hL ht (min_le_left _ _) h).trans (mul_le_mul_of_nonneg_right
    (by linarith [show t ≤ ε/3 from min_le_right _ _]) (zero_le_one.trans hL))

theorem log_small (ht : 0 < t) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ t * Real.sqrt L := by
  have up : Tendsto Real.sqrt atTop atTop := tendsto_atTop.2 fun u =>
    (eventually_ge_atTop (u^2)).mono fun _ h => Real.le_sqrt_of_sq_le h
  filter_upwards [up.eventually (Real.isLittleO_log_id_atTop.bound
    (by positivity : 0 < t/2)),eventually_ge_atTop (0:ℝ)] with L h hL
  rw [id,Real.norm_eq_abs,Real.norm_eq_abs,Real.log_sqrt hL,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith [le_abs_self (Real.log L / 2)]

theorem linear_small {r : ℝ} (pr : 0 < r) (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L/r → vanCost k ≤ ε*L := by
  obtain ⟨c,pc,hc⟩ := threshold_cost pe
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),log_small (Real.sqrt_pos.mpr (mul_pos pc pr))]
    with L hL ll h k hk le
  have p := zero_lt_one.trans_le hL
  have p' := zero_lt_one.trans_le ll
  have b := pow_le_pow_left₀ p'.le h 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt p.le] at b
  apply hc L hL ll k hk
  apply le.trans
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ pr (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left b p.le]

end Spec

end
end LocalXII
