import Arithmetic.TopDiscrepancy
import Arithmetic.SmallCost

/-! A constant in the uniform exponential estimate (31).
Even the bound 1/n suffices once the final degree is positive. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
noncomputable section

variable {m n k : ℕ} {a c η : ℝ} {D H G : ℤ[X]} {w : ℕ → ℝ} {r : Bool}

theorem topBudget_pos (m k : ℕ) : 0 < topBudget m k := by
  have hc := Nat.choose_pos (by omega : k ≤ 2*k)
  have := normFactor_pos k
  have := Nat.factorial_pos k
  have := scalarProduct_pos m k (extra m k)
  unfold topBudget
  positivity

theorem normFactor_le (k : ℕ) : normFactor k ≤ 2*(k:ℝ)+1 := by
  have hx := normFactor_sq k
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem budget_log (hm : Regular m) (hk0 : 0 < k) (hk : k ≤ cap m) :
    Real.log (topBudget m k) ≤ 14*k*Real.log m := by
  have hn := normFactor_pos k
  have hc := Nat.choose_pos (by omega : k ≤ 2*k)
  have he := Nat.factorial_pos k
  have hp := scalarProduct_pos m k (extra m k)
  have hb : Real.log ((2*k).choose k : ℝ) ≤ 2*k := by
    have hu : ((2*k).choose k : ℝ) ≤ 2^(2*k) :=
      by exact_mod_cast (Nat.choose_le_two_pow (2*k) k (by omega)).le
    have hv := Real.log_le_log (by positivity) hu
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hv
    linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  have hs : Real.log (scalarProduct m k (extra m k)) ≤ k :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (scalarProduct_le hm hk (Subset.refl _))
  have hl := (Real.log_le_self hn.le).trans (normFactor_le k)
  have hi : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hu := mul_le_mul_of_nonneg_left (log_cap hm hk hk0) (Nat.cast_nonneg (α := ℝ) k)
  have hv := mul_le_mul_of_nonneg_left hm.log_one (Nat.cast_nonneg (α := ℝ) k)
  rw [topBudget,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith only [hb,hs,hl,hi,hu,hv,factorial_log (le_refl k),
    Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem thirty_one (hm : Regular m) (hk0 : 0 < k) (hk : k ≤ cap m) :
    topBudget m k ≤ Real.exp (28*k*Real.log (scale m)) := by
  rw [← Real.log_le_iff_le_exp (topBudget_pos _ _)]
  have he := log_scale_bound (m := m) (by have := hm.room.1; omega)
  linarith only [budget_log hm hk0 hk,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

theorem budget_le (hm : Regular m) (hn : InBlock m n) (hk0 : 0 < k) (hk : k ≤ cap m) :
    topBudget m k / (n:ℝ)^(k+1) ≤ 1/n := by
  have hp := hn.pos
  have he : 14 * Real.log m ≤ Real.log n := by
    have hg : scale m ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast block_pos _) (by exact_mod_cast hn.1)
    linarith [hm.small,width_le_scale hm.ge,hm.log_one]
  have hb : topBudget m k ≤ (n:ℝ)^k := by
    rw [← Real.log_le_log_iff (topBudget_pos _ _) (by positivity),Real.log_pow]
    linarith only [budget_log hm hk0 hk,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,one_mul]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem target_uniform (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a c G, InBlock m n → Allowed m a →
      Success m n k r a c G →
      ∃ (D : ℤ[X]) (w : ℕ → ℝ),
        (∀ j < n, |w j| ≤ c) ∧ (r = true → Reflects n k w) ∧
        Realizes n (orderPoly m k) (listPoly (retained m k a)) G w ∧
        Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D ∧
        ¬(X-1)^(k+1) ∣ D ∧ powerMoment n k (D.map toReal) ≠ 0 ∧
        NearMeans m n k a (η * width m) D w ∧
        |moment n k (D.map toReal) - moment n k (wordPoly ℝ n w)| ≤
          topBudget m k / (n:ℝ)^(k+1) ∧
        topBudget m k ≤ Real.exp (28*k*Real.log (scale m)) ∧
        topBudget m k / (n:ℝ)^(k+1) ≤ 1/n := by
  filter_upwards [regular_eventually,twenty_eight hη] with m hm ht
  intro n k r a c G hn ha h
  obtain ⟨_,_,_,w,_,hw,hr,hg,hH,_,hh⟩ := ht n k r a c G hn ha h
  obtain ⟨D,hD,_,he,hp,hc,hv⟩ := target hm.room hn h.2.1 ha hH hg hh
  exact ⟨D,w,hw,hr,hg,hD,he,hp,hc,hv,thirty_one hm h.1 h.2.1,budget_le hm hn h.1 h.2.1⟩

end
end Arithmetic.Legendre
