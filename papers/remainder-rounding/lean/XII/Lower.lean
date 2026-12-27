import XII.Summation
import XII.ScaleAt

/-! The lower neighbors of one and prime-power orders. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {n k s t D P Q : ℕ}

theorem pp_mul_same (hp : IsPrimePow P) (hq : IsPrimePow Q) (he : P.minFac = Q.minFac) :
    IsPrimePow (P*Q) := by
  obtain ⟨p,i,hp',rfl⟩ := power_cases hp
  obtain ⟨q,j,hq',rfl⟩ := power_cases hq
  rw [minFac_pow_succ hp',minFac_pow_succ hq'] at he
  subst q
  rw [← pow_add]
  exact hp'.isPrimePow.pow (by omega)

theorem lower_simple (m : ℕ → ℕ) (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c)
    (ht : (m t:ℝ) ≤ c) :
    lowerFee m s t ≤ downCost s t * c := by
  by_cases hu : downCost s t = 0
  · simp [lowerFee,hu]
  have hd := (down_iff.mp hu).1
  have hp := Nat.totient_pos.mpr hs
  have hv : (t.totient:ℝ) ≤ s.totient :=
    by exact_mod_cast Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd hd)
  apply mul_le_mul_of_nonneg_left _ (down_nonneg _ _)
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul ht hv (by positivity) hc

theorem lower_first (n k : ℕ) (hs : IsPrimePow s) :
    lowerFee (raised n k) s 1 = score k s + rate s := by
  rw [lowerFee,downCost,if_pos (one_dvd _),Nat.div_one,lambda_pp hs,raised_one,
    Nat.totient_one,Nat.cast_one,Nat.cast_add,Nat.cast_one,score,rate]
  ring

theorem Range.lower_chain (h : Range n k) (hs : IsPrimePow s)
    (ht : t ≠ 1) :
    lowerFee (raised n k) s t ≤ downCost s t * (2+2*depth n k s) := by
  by_cases hu : downCost s t = 0
  · simp [lowerFee,hu]
  have hd := (down_iff.mp hu).1
  have hp := Nat.totient_pos.mpr hs.pos
  have hv : (t.totient:ℝ) ≤ s.totient :=
    by exact_mod_cast Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd hd)
  have he := hs.dvd hd ht
  have hh := h.b_phi he
  rw [pp_base he hs hd,mul_assoc (2:ℝ),← depth_phi n k hs] at hh
  have hm : (raised n k t:ℝ) ≤ b n k t + (2:ℝ) := by
    rw [raised_of_ne ht]
    exact_mod_cast (h.free he).2
  apply mul_le_mul_of_nonneg_left _ (down_nonneg _ _)
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) t.totient)]

theorem Range.low_pp (h : Range n k) (hs : IsPrimePow s) (D : ℕ) :
    lowSum (raised n k) D s ≤ score k s + rate s + Real.log s * (2+2*depth n k s) := by
  have hc : 0 ≤ 2+2*depth n k s := by have := h.depth_pos hs; positivity
  have hp : 0 < score k s + rate s := add_pos (score_pos h.pos hs) (rate_pos hs)
  let c := score k s + rate s
  have hu (t : ℕ) (_ : t ∈ Icc 1 D) :
      lowerFee (raised n k) s t ≤ (if t = 1 then c else 0) +
        downCost s t * (2+2*depth n k s) := by
    by_cases e : t = 1
    · rw [e,lower_first n k hs,if_pos rfl]
      exact le_add_of_nonneg_right (mul_nonneg (down_nonneg _ _) hc)
    rw [if_neg e,zero_add]
    exact h.lower_chain hs e
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_ite_eq',← sum_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (down_sum hs.pos _) hc)
  split
  · exact le_rfl
  exact hp.le

theorem low_one (m : ℕ → ℕ) (D : ℕ) : lowSum m D 1 = 0 := by
  apply sum_eq_zero
  intro t _
  have he : downCost 1 t = 0 := by
    by_contra ht
    obtain ⟨hd,hp⟩ := down_iff.mp ht
    rw [Nat.eq_one_of_dvd_one hd,Nat.div_one] at hp
    exact hp.ne_one rfl
  rw [lowerFee,he,zero_mul]

theorem low_extra (n k : ℕ) (hs : 0 < s)
    (hp : ¬IsPrimePow s) (ht : downCost s t ≠ 0) (hn : ¬IsPrimePow t) :
    lowerFee (raised n k) s t ≤ downCost s t := by
  have hh : t ≠ 1 := by
    rintro rfl
    have hu := (down_iff.mp ht).2
    exact hp (by simpa using hu)
  have hl : raised n k t ≤ 1 := by
    rw [raised_of_ne hh,copies,if_neg hh,if_neg hn]
    split <;> omega
  simpa only [mul_one] using lower_simple (raised n k) hs
    (by norm_num : (0:ℝ) ≤ 1) (t:=t) (by exact_mod_cast hl)

end
end XII
