import XII.Tuning

/-! Part B (9), including exact density and extension from the free sites to the parent period. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k L t Z d : ℕ} {τ γ : ℝ} {G : ℤ[X]} {z : ℂ}

theorem Tuned.pair_zero (h : Tuned P Q r n k L t Z τ) (hg : Littlewood n G)
    (ht : ∀ w : ℂ, IsPrimitiveRoot w t → aeval w G = aeval w (assigned P Z n k t τ)) :
    ∑ i ∈ range n, pulse P Z i * ((G.coeff i:ℂ)-scaled P Z n k t τ i) = 0 := by
  apply h.support.pair (w:=fun i => (G.coeff i:ℂ)-scaled P Z n k t τ i)
  intro w hw
  have he : testAt n (fun i => (G.coeff i:ℂ)-scaled P Z n k t τ i) w =
      testAt n (fun i => (G.coeff i:ℂ)) w - testAt n (scaled P Z n k t τ) w := by
    simp only [testAt,sub_mul,sum_sub_distrib]
  rw [he,int_test hg.1,h.scaled_test hw.pow_eq_one,ht w hw,sub_self]

theorem Tuned.discrepancy (h : Tuned P Q r n k L t Z τ) (hg : Littlewood n G)
    (ht : ∀ w : ℂ, IsPrimitiveRoot w t → aeval w G = aeval w (assigned P Z n k t τ)) :
    (∑ i ∈ range n, penalty P Z G i) = (1-intensity n k t τ) * (1-1/(radix P:ℝ)) * n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have he := sum_congr (s₁:=range n) rfl (fun i hi =>
    penalty_cast h.left hg (mem_range.mp hi) Z k t τ)
  rw [he,sum_sub_distrib,h.pair_zero hg ht,sub_zero,← Complex.ofReal_sum,← mul_sum,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,density h.left h.p_dvd]
  congr 1
  ring

theorem Tuned.discrepancy_le (h : Tuned P Q r n k L t Z τ) (hg : Littlewood n G)
    (ht : ∀ w : ℂ, IsPrimitiveRoot w t → aeval w G = aeval w (assigned P Z n k t τ)) :
    ∑ i ∈ range n, penalty P Z G i ≤ 3*τ*n := by
  rw [h.discrepancy hg ht]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := sub_nonneg.mpr h.quant.range.2
  exact (mul_le_of_le_one_right he (sub_le_self _ (by positivity))).trans
    (by linarith only [h.quant.lower])

theorem discrepancy_filter (P Z n : ℕ) (G : ℤ[X]) :
    ∑ i ∈ range n, penalty P Z G i =
      ∑ i ∈ (range n).filter (fun i => ¬selected P i), |(G.coeff i:ℝ)-pattern P Z i| := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [penalty,ite_not]
  have he : ‖(G.coeff i:ℂ)-pulse P Z i‖ = |(G.coeff i:ℝ)-pattern P Z i| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_intCast,
      Complex.ofReal_intCast]
    rfl
  rw [he]

theorem extend_parent (h : Pair P Q) (hz : IsPrimitiveRoot z (P*Q)) :
    ∃ g : ℕ → ℂ, Function.Periodic g (parent P Q) ∧ (∀ i, ‖g i‖ = 1) ∧
      ∀ i, selected P i → g i = z^i := by
  let d := parent P Q
  have hu : ∀ a : ℕ, ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i, selected P i → i%d = a → w = z^i := by
    intro a
    by_cases he : ∃ i, selected P i ∧ i%d = a
    · obtain ⟨i,hi,ha⟩ := he
      refine ⟨z^i,by rw [norm_pow,primitive_norm (Nat.mul_pos h.left.pos h.right.pos) hz,one_pow],
        fun j hj hb => ?_⟩
      have hh := selected_unique h hi hj (ha.trans hb.symm)
      have hp := cycles_pow hz.pow_eq_one
      exact (cycle_mod hp i).symm.trans ((congrArg (fun l : ℕ => z^l) hh).trans (cycle_mod hp j))
    exact ⟨1,norm_one,fun i hi ha => (he ⟨i,hi,ha⟩).elim⟩
  choose v hv using hu
  refine ⟨fun i => v (i%d),?_,fun i => (hv _).1,fun i hi => (hv _).2 i hi rfl⟩
  intro i
  exact congrArg v (Nat.add_mod_right i d)

end
end XII
