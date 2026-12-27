import XII.List
import Arithmetic.Price

/-! Strict factorial bounds at every eligible length. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d j i P Q : ℕ}

theorem level_lb (hk : 0 < k) : Real.log 2 ≤ level k :=
  Real.log_le_log (by norm_num) (by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith)

theorem level_pos (hk : 0 < k) : 0 < level k :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (level_lb hk)

theorem Range.order (h : Range n k) : k < n :=
  lt_of_lt_of_le (show k < 2*k by have := h.pos; omega)
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h.long)

theorem Range.npos (h : Range n k) : 0 < n := h.pos.trans h.order

theorem Range.large (h : Range n k) : 4 * level k ≤ Real.log n := by
  have hk := h.pos
  have hl := Real.log_le_log (y := (n:ℝ)) (by positivity : 0 < (2 * (k:ℝ))^4) (by exact_mod_cast h.long)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  exact hl

theorem Range.log_pos (h : Range n k) : 0 < Real.log n :=
  lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<4) (level_pos h.pos)) h.large

theorem score_eq (k d : ℕ) : score k d = k * rate d := by rw [score,rate,mul_div_assoc]

theorem rate_pos (hd : IsPrimePow d) : 0 < rate d := by
  simpa only [score_eq,Nat.cast_one,one_mul] using score_pos (by decide : 0 < 1) hd

theorem rate_le (hd : IsPrimePow d) : rate d ≤ Real.log 2 := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  have hφ := Nat.totient_pos.mpr (pow_pos hp.pos (i+1))
  rw [rate,minFac_pow_succ hp,div_le_iff₀ (by positivity),mul_comm,← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hp.pos)
  have he : p ≤ 2^(p^(i+1)).totient := by
    rw [Nat.totient_prime_pow_succ hp]
    have ht : p ≤ 2^(p-1) := by
      have := @Nat.lt_two_pow_self (p-1)
      have := hp.two_le
      omega
    exact ht.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)))
  exact_mod_cast he

theorem b_le (n k d : ℕ) : b n k d ≤ k :=
  Finset.sup_le fun _ hj => (mem_indices.mp hj).1

theorem b_lower (hj : j ≤ k) (h : charge n j < Real.exp (score k d)) :
    j ≤ b n k d :=
  Finset.le_sup (f := id) (mem_indices.mpr ⟨hj,h⟩)

theorem b_mono (h : score k P ≤ score k Q) (n : ℕ) : b n k P ≤ b n k Q := by
  apply Finset.sup_le
  intro j hj
  obtain ⟨hj,ht⟩ := mem_indices.mp hj
  exact b_lower hj (ht.trans_le (Real.exp_le_exp.mpr h))

theorem charge_mono (hn : 0 < n) (h : i ≤ j) (hj : j ≤ n) : charge n i ≤ charge n j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    have he : charge n (j+1) = charge n j * ((n:ℝ) / ((j : ℝ)+1)) := by
      rw [charge,charge,pow_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_div_comm,mul_comm (j.factorial : ℝ)]
    rw [he]
    apply le_mul_of_one_le_right (charge_pos hn _).le
    exact (one_le_div (by positivity : 0 < (j:ℝ)+1)).mpr (by exact_mod_cast hj)

theorem below_b (hk : k ≤ n) (hi : 0 < i) (h : i ≤ b n k d) :
    charge n i < Real.exp (score k d) := by
  obtain ⟨j,hj,hij⟩ := (Finset.le_sup_iff hi).mp h
  obtain ⟨hj,hs⟩ := mem_indices.mp hj
  exact (charge_mono (hi.trans_le (h.trans ((b_le n k d).trans hk))) hij
    (hj.trans hk)).trans_lt hs

theorem b_mem (hk : 0 < k) (hd : IsPrimePow d) (hn : k ≤ n) :
    b n k d ∈ indices n k d := by
  rw [mem_indices]
  refine ⟨b_le _ _ _,?_⟩
  rcases Nat.eq_zero_or_pos (b n k d) with e|e
  · rw [e]
    simpa [charge] using Real.one_lt_exp_iff.mpr (score_pos hk hd)
  exact below_b hn e le_rfl

theorem b_pos (hk : 0 < k) (hn : k ≤ n) :
    0 < b n k d ↔ Real.log n < score k d := by
  have := hk.trans_le hn
  have he : charge n 1 = n := by simp [charge]
  rw [Real.log_lt_iff_lt_exp (by positivity),← he]
  exact ⟨fun hm => below_b hn (by decide : 0 < 1) hm, fun hm => b_lower hk hm⟩

theorem charge_log (hn : 0 < n) (j : ℕ) :
    Real.log (charge n j) = (j:ℝ) * Real.log n - Real.log j.factorial := by
  have h := Nat.factorial_pos j
  rw [charge,Real.log_div (by positivity) (by positivity),Real.log_pow]

theorem Range.b_est (h : Range n k) (hd : IsPrimePow d) :
    (b n k d:ℝ) * Real.log n < 2 * score k d := by
  have he := Real.log_lt_log (charge_pos h.npos _) (mem_indices.mp (b_mem h.pos hd h.order.le)).2
  rw [Real.log_exp,charge_log h.npos] at he
  have hk : Real.log k ≤ Real.log n / 2 := by
    have hu : Real.log k ≤ level k := Real.log_le_log
      (by exact_mod_cast h.pos) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith [h.large,h.log_pos]
  linarith [factorial_log (b_le n k d),
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (b n k d))]

theorem Range.b_lt (h : Range n k) (hd : IsPrimePow d) : b n k d < k := by
  have he := h.b_est hd
  rw [score_eq] at he
  have hh : 2 * rate d ≤ Real.log n := by
    linarith [rate_le hd,h.large,level_lb h.pos,h.log_pos]
  have hk : (b n k d:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ h.log_pos.le
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  exact_mod_cast hk

theorem Range.maximal (h : Range n k) (hd : IsPrimePow d) :
    score k d ≤ ((b n k d:ℝ)+1) * Real.log n - Real.log (b n k d + 1).factorial := by
  have hu : Real.exp (score k d) ≤ charge n (b n k d + 1) :=
    le_of_not_gt fun h' => (Nat.not_succ_le_self _) (b_lower (h.b_lt hd) h')
  have hl := Real.log_le_log (Real.exp_pos _) hu
  rwa [Real.log_exp,charge_log h.npos,Nat.cast_add,Nat.cast_one] at hl

end
end XII
