import F167.Weights

/-! The exact ceiling adds at most the lower divisor sum, including absent orders. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {s t D : ℕ} {m l : ℕ → ℕ}

def lowerFee (m : ℕ → ℕ) (s t : ℕ) :=
  downCost s t * ((m t:ℝ) * t.totient / s.totient)

def upperFee (m : ℕ → ℕ) (s t : ℕ) :=
  downCost t s * (m t:ℝ)

def fee (m : ℕ → ℕ) (s t : ℕ) := lowerFee m s t + upperFee m s t

def bill (m : ℕ → ℕ) (D s : ℕ) := ∑ t ∈ Icc 1 D, fee m s t

/-- B §2 uses m = copies here. A §4 uses raised to include one extra factor at 1. -/
def key (m : ℕ → ℕ) (D s : ℕ) := ∏ t ∈ Icc 1 D, F167.factor m s t

theorem fee_eq (m : ℕ → ℕ) (hs : 0 < s) (ht : 0 < t) :
    fee m s t = (m t:ℝ) * min 1 ((t.totient:ℝ)/s.totient) * Real.log (F167.primeRatio s t) := by
  have hv : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  apply mul_left_cancel₀ hv.ne'
  rw [fee,lowerFee,upperFee]
  calc _
      = (m t:ℝ)*(downCost s t * t.totient + downCost t s * s.totient) := by
        field_simp
        ring
    _ = _ := by rw [F167.weight_identity hs ht]; ring

theorem fee_nonneg (m : ℕ → ℕ) (s t : ℕ) : 0 ≤ fee m s t :=
  add_nonneg (mul_nonneg (down_nonneg _ _) (by positivity))
    (mul_nonneg (down_nonneg _ _) (by positivity))

theorem fee_mono (h : m t ≤ l t) (s : ℕ) : fee m s t ≤ fee l s t := by
  have := down_nonneg s t
  have := down_nonneg t s
  unfold fee lowerFee upperFee
  gcongr

theorem key_pos (m : ℕ → ℕ) (D s : ℕ) : 0 < key m D s :=
  prod_pos fun _ _ => Nat.pow_pos (F167.ratio_pos _ _)

theorem key_log (m : ℕ → ℕ) (D s : ℕ) :
    Real.log (key m D s) = ∑ t ∈ Icc 1 D, Real.log (F167.factor m s t) := by
  rw [key,Nat.cast_prod,Real.log_prod _ _ (fun t _ => (F167.factor_pos m s t).ne')]

theorem ceil_fee (m : ℕ → ℕ) (hs : 0 < s) (ht : 0 < t) :
    Real.log (F167.factor m s t) ≤ fee m s t + downCost s t := by
  rw [fee_eq m hs ht]
  by_cases hu : s ∣ t ∧ IsPrimePow (t/s)
  · have hv : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
    have hφ : (s.totient:ℝ) ≤ t.totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hu.1)
    rw [F167.factor,Nat.cast_pow,Real.log_pow,min_eq_left ((one_le_div hv).mpr hφ),mul_one,
      Nat.ceil_natCast]
    exact le_add_of_nonneg_right (down_nonneg _ _)
  have he : Real.log (F167.primeRatio s t) = downCost s t := by
    rw [F167.primeRatio,if_neg hu]
    split_ifs with h
    · rw [downCost,if_pos h.1,ArithmeticFunction.vonMangoldt_apply,if_pos h.2]
    have hd := not_not.mp (mt down_iff.mp h)
    simp [hd]
  rw [F167.factor,Nat.cast_pow,Real.log_pow,he,← one_mul (downCost s t)]
  have hh : 0 ≤ (m t:ℝ) * min 1 ((t.totient:ℝ)/s.totient) := by positivity
  linarith only [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hh).le (down_nonneg s t)]

theorem key_bound (m : ℕ → ℕ) (D : ℕ) (hs : 0 < s) :
    Real.log (key m D s) ≤ bill m D s + Real.log s := by
  rw [key_log]
  refine (sum_le_sum (s:=Icc 1 D) (fun _ ht => ceil_fee m hs (mem_Icc.mp ht).1)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (down_sum hs _)

theorem bill_bound {U : ℕ} (hm : ∀ t, m t ≤ l t) (hl : F167.Supported l U) (s D : ℕ) :
    bill m D s ≤ bill l U s := by
  let S := (Icc 1 D).filter (fun t => t ≤ U)
  have he : bill l D s = ∑ t ∈ S, fee l s t := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro t ht hn
    have hu : U < t := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
    simp [fee,lowerFee,upperFee,hl _ hu]
  have hh : S ⊆ Icc 1 U := fun t ht => mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  refine (show bill m D s ≤ bill l D s from sum_le_sum (fun t _ => fee_mono (hm t) s)).trans ?_
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => fee_nonneg _ _ _)

end
end XII
