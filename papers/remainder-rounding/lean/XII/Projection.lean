import XII.Discrepancy

/-! Part B (10) from actual signs, the reserved value, and all parent divisors. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k L t Z d i : ℕ} {τ γ : ℝ} {G : ℤ[X]} {z : ℂ}

theorem against_period (hg : G.natDegree < n) (hd : 0 < d) {g : ℕ → ℂ}
    (hu : Function.Periodic g d)
    (he : ∀ a : ℕ, 0 < a → a ∣ d → ∀ w : ℂ, IsPrimitiveRoot w a → aeval w G = 0) :
    ∑ i ∈ range n, (G.coeff i:ℂ)*g i = 0 := by
  simp only [mul_comm _ (g _)]
  apply test_pair (w:=fun i => (G.coeff i:ℂ)) hd hu
  intro w hw
  right
  have ha := orderOf_dvd_iff_pow_eq_one.mpr hw
  rw [int_test hg,he (orderOf w) (Nat.pos_of_dvd_of_pos ha hd) ha w (IsPrimitiveRoot.orderOf w)]

theorem penalty_dom (P Z : ℕ) {g : ℕ → ℂ} (hg : ‖g i‖ = 1) (hz : ‖z‖ = 1)
    (hs : selected P i → g i = z^i) (G : ℤ[X]) :
    ‖((G.coeff i:ℂ)-pulse P Z i)*(z^i-g i)‖ ≤ 2*penalty P Z G i := by
  by_cases hi : selected P i
  · rw [hs hi,sub_self,mul_zero,norm_zero,penalty,if_pos hi,mul_zero]
  rw [norm_mul,penalty,if_neg hi,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hz,one_pow,hg]; norm_num)

theorem Tuned.project_eq (h : Tuned P Q r n k L t Z τ) (hg : Littlewood n G)
    (he : ∀ a : ℕ, 0 < a → a ∣ parent P Q → ∀ w : ℂ, IsPrimitiveRoot w a → aeval w G = 0)
    (hz : IsPrimitiveRoot z (P*Q)) {g : ℕ → ℂ} (hu : Function.Periodic g (parent P Q)) :
    aeval z G = ∑ i ∈ range n, ((G.coeff i:ℂ)-pulse P Z i)*(z^i-g i) := by
  have hh := parent_dvd P Q
  have hn := hh.trans h.s_dvd
  have hp := h.support.orthogonal h.period hn hu (fun hc => h.off (hc.trans hh))
  have hs : ∑ i ∈ range n, pulse P Z i*z^i = 0 :=
    h.support.orthogonal h.period h.s_dvd (cycles_pow hz.pow_eq_one) h.off
  simp only [sub_mul,mul_sub,sum_sub_distrib,hp,hs,against_period hg.1
    (parent_pos h.toPair) hu he,sub_zero]
  exact (int_test hg.1 z).symm

theorem Tuned.project_le (h : Tuned P Q r n k L t Z τ) (hg : Littlewood n G)
    (ht : ∀ w : ℂ, IsPrimitiveRoot w t → aeval w G = aeval w (assigned P Z n k t τ))
    (he : ∀ a : ℕ, 0 < a → a ∣ parent P Q → ∀ w : ℂ, IsPrimitiveRoot w a → aeval w G = 0)
    (hz : IsPrimitiveRoot z (P*Q)) :
    ‖aeval z G‖ ≤ 6*τ*n := by
  obtain ⟨g,hu,hb,hs⟩ := extend_parent h.toPair hz
  rw [h.project_eq hg he hz hu]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (sum_le_sum (s:=range n) (fun i _ =>
    penalty_dom P Z (hb i) (primitive_norm h.s_pos hz) (hs i) G))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.discrepancy_le hg ht)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Tuned.incompatible (h : Tuned P Q r n k L t Z (tolerance n r γ))
    (hg : Littlewood n G)
    (ht : ∀ w : ℂ, IsPrimitiveRoot w t → aeval w G =
      aeval w (assigned P Z n k t (tolerance n r γ)))
    (he : ∀ a : ℕ, 0 < a → a ∣ parent P Q → ∀ w : ℂ, IsPrimitiveRoot w a → aeval w G = 0)
    (hz : IsPrimitiveRoot z (P*Q)) :
    ‖aeval z G‖ ≤ 6*Real.exp (γ*r) := by
  have hn := h.npos
  refine (h.project_le hg ht he hz).trans_eq ?_
  rw [tolerance,mul_assoc,div_mul_cancel₀ _ (by positivity)]

end
end XII
