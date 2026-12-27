import XII.Solver
import XII.Payments

/-! Explicit degree-fifteen numerator for the real correction and a sufficient small-amplitude cutoff. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {D n P Q : ℕ} {τ γ : ℝ}

def amplitude (n : ℕ) := Real.exp (-(Real.log n/4))

theorem bound_le (h : 0 < D) : bound D ≤ 4*D := by
  have he : (1:ℝ) ≤ D := by exact_mod_cast h
  unfold bound
  linarith

theorem error_le (h : 0 < D) (n : ℕ) : error n D ≤ 640 * (D:ℝ)^8 / n := by
  have he : (1:ℝ) ≤ D := by exact_mod_cast h
  unfold error quadError quadBound
  rw [Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := one_le_pow₀ (n:=3) he
  calc _
      ≤ (5*(D:ℝ)^3)*D*(8*(2*D)^4) := by gcongr <;> linarith
    _ = _ := by ring

theorem repair_le (h : 0 < D) (n : ℕ) : repairCost n D ≤ 10240*(D:ℝ)^15 / n := by
  have he : (1:ℝ) ≤ D := by exact_mod_cast h
  have ht : 1+(D:ℝ)^3 ≤ 2*(D:ℝ)^3 := by linarith [one_le_pow₀ (n:=3) he]
  have hr := mul_le_mul ht (error_le h n) (error_nonneg _ _) (by positivity)
  unfold repairCost residualCost
  have hv := mul_le_mul (bound_le h) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (error_nonneg _ _))) (by positivity)
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (D:ℝ)^3)).trans_eq (by ring)

theorem room_of (hd : 0 < D) (hn : 0 < n) (ht : τ ≤ 1/8)
    (he : 8*(D:ℝ)^5 ≤ Real.exp (Real.log n/4))
    (hp : 10240*(D:ℝ)^15/n ≤ τ) : Room n D (amplitude n) τ := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  refine ⟨hn,?_,Real.exp_le_one_iff.mpr (by linarith [Real.log_natCast_nonneg n]),?_,
    (repair_le hd n).trans hp⟩
  · have hh : 640*(D:ℝ)^11 ≤ 10240*(D:ℝ)^15 := by
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hd' (by decide)) (by positivity)
        (by norm_num)
    calc _
        ≤ (D:ℝ)^3*(640*(D:ℝ)^8/n) := mul_le_mul_of_nonneg_left (error_le hd n) (by positivity)
      _ = 640*(D:ℝ)^11/n := by ring
      _ ≤ 10240*(D:ℝ)^15/n := div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ _ := hp.trans (ht.trans (by norm_num))
  have hs : 8*(D:ℝ)^5*amplitude n ≤ 1 := by
    rw [amplitude,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact he
  have hv : 0 ≤ amplitude n := (Real.exp_pos _).le
  calc _
      ≤ (D:ℝ)*((D:ℝ)^3*((4*D)*amplitude n)) := by gcongr; exact bound_le hd
    _ ≤ _ := by linarith only [hs,ht]

theorem uniform_space (h : Family P Q) (hg : 0 < γ) :
    ∀ᶠ r : ℕ in atTop, Room (sites P Q r) (4*demand Q r)
      (amplitude (sites P Q r)) (tolerance (sites P Q r) r γ) := by
  filter_upwards [h.dominates hg (8*2^5) 5,h.beats hg (10240*2^15) 15,
    h.linear_small γ (by norm_num : (0:ℝ)<1/4),
    (h.tiny γ).eventually (ge_mem_nhds (show (0:ℝ)<1/8 by norm_num)),
    eventually_gt_atTop 0] with r hx hy hh ht hr
  have hk := (pow_pos hr 3).trans_le (h.k_lower r)
  have hw : (↑(4*demand Q r:ℕ):ℝ) ≤ 2*scaleSize (sites P Q r) (demand Q r) := by
    push_cast
    linarith only [scale_k (sites P Q r) (demand Q r)]
  refine room_of (by omega) (sites_pos _ _ _) ht ?_ ?_
  · apply le_trans _ (Real.exp_le_exp.mpr (by linarith only [hh] :
        γ*r ≤ Real.log (sites P Q r)/4))
    apply le_trans _ hx
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 5)
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)
  apply le_trans _ hy.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 15)
    (by norm_num : (0:ℝ) ≤ 10240)).trans_eq (by ring)

end
end XII.Frame
