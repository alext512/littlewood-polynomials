import Arithmetic.PowerMean
import Arithmetic.SignalError

/-! Uniform error in (29) including the cost of the rational scalar,
the simultaneous evaluation bound and grade symmetrization. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m k d q : ℕ} {a η : ℝ} {s : Finset ℕ}

theorem ramScalar_pos (d q : ℕ) : 0 < ramScalar d q :=
  pow_pos (Nat.minFac_pos _) _

theorem scalar_gap (hd : IsPrimePow d) (q : ℕ) :
    ramMean d q ≤ Real.log (ramScalar d q) ∧
      Real.log (ramScalar d q) ≤ ramMean d q + Real.log d.minFac := by
  have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  have hl := Real.log_natCast_nonneg d.minFac
  have he : ((q%d.totient:ℕ):ℝ)/d.totient ≤ 1 :=
    (div_le_one ht).mpr (by exact_mod_cast (Nat.mod_lt q (Nat.totient_pos.mpr hd.pos)).le)
  have he' : (0:ℝ) ≤ ((q%d.totient:ℕ):ℝ)/d.totient := by positivity
  rw [quotient_log hd,ramScalar,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith [mul_le_mul_of_nonneg_right he hl,mul_nonneg he' hl]

theorem same_cost (hm : Regular m) (hk : k ≤ cap m) (hd : IsPrimePow d)
    (ht : s ⊆ extra m k) :
    ∑ e ∈ sameBase d s, price m k e ≤ 96*k / width m := by
  have hp := Nat.minFac_prime hd.ne_one
  have hp0 : (0:ℝ) < d.minFac := by exact_mod_cast hp.pos
  have he : ∀ i ∈ sameBase d s, i.minFac = d.minFac := fun _ hi => (mem_filter.mp hi).2.symm
  have hs : sameBase d s ⊆ extra m k := (filter_subset _ _).trans ht
  have hu := single_base_inv (D := m^5) hp (fun i hi =>
    ⟨powers_primePow (hs hi),he i hi,extra_le hm.room.1 hm.room.2.1 hk (hs hi)⟩)
  rw [le_div_iff₀ (width_pos hm.ge),mul_comm]
  calc _
      ≤ ∑ e ∈ sameBase d s, 12*k*Real.log d.minFac^2*(e:ℝ)⁻¹ := by
        rw [mul_sum]
        exact sum_le_sum fun e h => by simpa only [he e h] using price_le hm hk (hs h)
    _ ≤ 12*k*Real.log d.minFac^2*(2/d.minFac) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ hp0]
      linarith [mul_le_mul_of_nonneg_left (log_sq_le hp.pos) (Nat.cast_nonneg (α := ℝ) k)]

theorem ramMean_close (hm : Regular m) (hk : k ≤ cap m) (hd : IsPrimePow d)
    (ht : s ⊆ extra m k) :
    score k d ≤ ramMean d (valuationSum m k d s) ∧
    ramMean d (valuationSum m k d s) ≤ score k d + 96*k / width m := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  have hl := Real.log_natCast_nonneg d.minFac
  rw [ramMean,valuationSum,Nat.cast_add,add_mul,add_div,score]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_left ?_ _⟩
  refine le_trans ?_ (same_cost hm hk hd ht)
  rw [Nat.cast_sum,sum_mul,sum_div,sameBase,sum_filter]
  apply sum_le_sum
  intro e he
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  by_cases hp : d.minFac = e.minFac
  · rw [if_pos hp,price,← hp,div_le_iff₀ hφ]
    have hb : (ramification d e:ℝ) ≤ d.totient :=
      by exact_mod_cast ramification_le hd (powers_primePow (ht he))
    linarith only [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ ((mult m k e:ℝ)+1)*Real.log d.minFac by positivity)]
  · simp [ramification,hp]

theorem evaluation_cost (hm : Regular m) (hk : k ≤ cap m) (hd : d ∈ extra m k)
    (ht : s ⊆ extra m k) :
    4 * (ramScalar d (valuationSum m k d s):ℝ) * d ≤
      Real.exp (score k d + Grid.loss m) := by
  have hp := powers_primePow hd
  have hd0 := hp.pos
  have he := ramScalar_pos d (valuationSum m k d s)
  have hl : Real.log d ≤ 5 * Real.log m := by
    have hh : (d:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast extra_le hm.room.1 hm.room.2.1 hk hd
    have hu := Real.log_le_log (by positivity) hh
    rwa [Real.log_pow,Nat.cast_ofNat] at hu
  have hx : 96*k / width m ≤ 600*cap m / width m :=
    div_le_div_of_nonneg_right (by
      have hh : (k:ℝ) ≤ cap m := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) k]) (width_pos hm.ge).le
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Grid.loss]
  linarith only [hm.log_one,hl,log_minFac_le hd0,hx,(ramMean_close hm hk hp ht).2,
    (scalar_gap hp (valuationSum m k d s)).2,Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem meanLog_close (hm : Regular m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : d ∈ extra m k) (hn : d ∉ s) :
    score k d ≤ meanLog d (pad m k s) ∧
    meanLog d (pad m k s) ≤ Real.log (ramScalar d (valuationSum m k d s)) ∧
    Real.log (ramScalar d (valuationSum m k d s)) ≤ score k d + Grid.loss m := by
  have hp := powers_primePow hd
  rw [meanLog_eq hm.room hk ha hs ht hp hn]
  refine ⟨(ramMean_close hm hk hp ht).1,(scalar_gap hp _).1,?_⟩
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hp.pos
  have hx := ramScalar_pos d (valuationSum m k d s)
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (evaluation_cost hm hk hd ht)
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 4 by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) h1)

end
end Arithmetic
