import XII.Lower

/-! The two full constituent powers give exactly the mixed test up to two simple rows. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k s t D P Q : ℕ}

theorem split_lower (hs : ¬IsPrimePow s) (ht : IsPrimePow t) (hd : downCost s t ≠ 0) :
    Pair t (s/t) ∧ s = t*(s/t) := by
  obtain ⟨hu,hp⟩ := down_iff.mp hd
  have he := (Nat.mul_div_cancel' hu).symm
  refine ⟨⟨ht,hp,fun h => hs ?_⟩,he⟩
  exact he.symm ▸ pp_mul_same ht hp h

theorem lower_many (n k : ℕ) (hs : 0 < s) (hp : ¬IsPrimePow s)
    (hu : ¬∃ P Q, Pair P Q ∧ s = P*Q) (D : ℕ) :
    lowSum (raised n k) D s ≤ Real.log s := by
  refine le_trans (sum_le_sum ?_) (down_sum hs (Icc 1 D))
  intro t _
  by_cases hd : downCost s t = 0
  · simp [lowerFee,hd]
  apply low_extra n k hs hp hd
  intro ht
  exact hu ⟨_,_,split_lower hp ht hd⟩

theorem Pair.main_cost (hp : Pair P Q) (m : ℕ → ℕ) :
    lowerFee m (P*Q) P = (m P:ℝ)*rate Q := by
  have hφ : (P.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.left.pos).ne'
  rw [lowerFee,downCost,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.left.pos,
    lambda_pp hp.right,Nat.totient_mul hp.coprime,Nat.cast_mul,rate]
  rw [mul_comm (m P:ℝ),mul_div_mul_left _ _ hφ]
  ring

theorem Pair.lower_bound (hp : Pair P Q) (h : Range n k) :
    lowerFee (raised n k) (P*Q) P ≤ b n k P * rate Q + 2*downCost (P*Q) P := by
  have hh : (raised n k P:ℝ) ≤ b n k P + (2:ℝ) := by
    rw [raised_of_ne hp.left.ne_one]
    exact_mod_cast (h.free hp.left).2
  rw [hp.main_cost,downCost,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.left.pos,
    lambda_pp hp.right]
  have hr : rate Q ≤ Real.log Q.minFac := by
    rw [rate]
    exact div_le_self (Real.log_natCast_nonneg _) (by exact_mod_cast Nat.totient_pos.mpr hp.right.pos)
  linarith [mul_le_mul_of_nonneg_right hh (rate_pos hp.right).le]

theorem Range.low_pair (h : Range n k) (hp : Pair P Q) (D : ℕ) :
    lowSum (raised n k) D (P*Q) ≤ mix n k P Q + 2*Real.log (P*Q:ℕ) := by
  let a := (b n k P:ℝ)*rate Q
  let c := (b n k Q:ℝ)*rate P
  have ha : 0 ≤ a := mul_nonneg (by positivity) (rate_pos hp.right).le
  have hc : 0 ≤ c := mul_nonneg (by positivity) (rate_pos hp.left).le
  have hs := Nat.mul_pos hp.left.pos hp.right.pos
  have he (t : ℕ) (_ : t ∈ Icc 1 D) :
      lowerFee (raised n k) (P*Q) t ≤
      ((if t = P then a else 0) + (if t = Q then c else 0)) + 2*downCost (P*Q) t := by
    have hu : 0 ≤ if t = P then a else 0 := by split <;> first | assumption | exact le_rfl
    have hv : 0 ≤ if t = Q then c else 0 := by split <;> first | assumption | exact le_rfl
    have hh := down_nonneg (P*Q) t
    by_cases hd : downCost (P*Q) t = 0
    · rw [lowerFee,hd,zero_mul,mul_zero,add_zero]
      exact add_nonneg hu hv
    by_cases ht : IsPrimePow t
    · obtain ⟨ht',he⟩ := split_lower hp.not_pp ht hd
      rcases hp.unique ht' he with ⟨h₁,_⟩|⟨_,h₂⟩
      · subst t
        rw [if_pos rfl]
        exact (hp.lower_bound h).trans (add_le_add (le_add_of_nonneg_right hv) le_rfl)
      subst t
      rw [if_pos rfl]
      have hh' := hp.swap.lower_bound h
      rw [mul_comm Q P] at hh'
      exact hh'.trans (add_le_add (le_add_of_nonneg_left hu) le_rfl)
    exact (low_extra n k hs hp.not_pp hd ht).trans (by linarith)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',← mul_sum]
  have hu : (if P ∈ Icc 1 D then a else 0) ≤ a := by split <;> first | exact ha | exact le_rfl
  have hv : (if Q ∈ Icc 1 D then c else 0) ≤ c := by split <;> first | exact hc | exact le_rfl
  exact add_le_add (add_le_add hu hv)
    (mul_le_mul_of_nonneg_left (down_sum hs _) (by norm_num))

end
end XII
