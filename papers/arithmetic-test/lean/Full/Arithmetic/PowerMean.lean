import Arithmetic.PowerNorm
import Arithmetic.Suborder

/-! The mean log over all conjugate evaluations. We keep the smaller
and higher powers as separate sums. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d e m k q : ℕ} {a : ℝ} {s : Finset ℕ}

def meanLog (d : ℕ) (P : ℤ[X]) :=
  (∑ z ∈ primitiveRoots d ℂ, Real.log ‖aeval z P‖) / d.totient

def ramMean (d q : ℕ) := (q:ℝ) * Real.log d.minFac / d.totient

theorem meanLog_eq (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : IsPrimePow d) (hn : d ∉ s) :
    meanLog d (pad m k s) = ramMean d (valuationSum m k d s) := by
  have he := pad_norm hm hk ha hs ht hd hn
  have hp : evalNorm d (pad m k s) ≠ 0 := by
    rw [he]; have := Nat.minFac_pos d; positivity
  rw [meanLog,← Real.log_prod _ _ (prod_ne_zero_iff.mp hp),← evalNorm,he,Real.log_pow,ramMean]

theorem quotient_log (hd : IsPrimePow d) (q : ℕ) :
    ramMean d q = (((q/d.totient:ℕ):ℝ) +
      ((q%d.totient:ℕ):ℝ)/d.totient) * Real.log d.minFac := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div q d.totient)
  rw [Nat.cast_add,Nat.cast_mul] at he
  rw [ramMean,div_eq_iff hφ.ne',add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hφ.ne']
  linarith only [congrArg (· * Real.log d.minFac) he]

theorem same_power_lower (hd : IsPrimePow d) (he : IsPrimePow e)
    (h : d.minFac = e.minFac) (hl : e < d) : e ∣ d := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  obtain ⟨q,j,hq,rfl⟩ := power_cases he
  rw [minFac_pow_succ hp,minFac_pow_succ hq] at h
  subst q
  exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hl).le

theorem smaller_in_list (hm : 2 ≤ m) (hk : 0 < k) (hd : d ∈ extra m k)
    (he : IsPrimePow e) (h : d.minFac = e.minFac) (hl : e < d) :
    e ∈ (extra m k).erase d := by
  obtain ⟨hp,hs⟩ := (mem_extra hm).mp hd
  have hx := (Grid.smaller_score hk hp (same_power_lower hp he h hl) he.ne_one hl.ne).2
  exact mem_erase.mpr ⟨hl.ne,(mem_extra hm).mpr ⟨he,hs.trans hx.le⟩⟩

theorem higher_one (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m) (ha : Allowed m a)
    (hd : IsPrimePow d) (hn : d ∉ retained m k a)
    (he : IsPrimePow e) (h : d.minFac = e.minFac) (hl : d < e) : mult m k e = 0 := by
  have hg := hm.1
  have hp := (eps_pos (by omega : 2 ≤ m)).trans_le ha.1
  have ht := Grid.smaller_score hk0 he (same_power_lower he hd h.symm hl) hd.ne_one hl.ne
  apply Nat.eq_zero_of_not_pos
  intro hi
  have hh := mult_retained (by omega : 0 < m) ((hm.order_le hk).trans (by omega))
    hp (ha.2.trans (by norm_num)) hd (hi.trans_le (mult_mono_score ht.2.le))
  exact hn hh

def sameBase (d : ℕ) (s : Finset ℕ) := s.filter fun e => d.minFac = e.minFac

theorem ramMean_eq (m k : ℕ) (hd : IsPrimePow d) (hn : d ∉ s) :
    ramMean d (valuationSum m k d s) =
      score k d + (∑ e ∈ (sameBase d s).filter (· < d),
        (e.totient:ℝ) * ((mult m k e:ℝ)+1) / d.totient * Real.log d.minFac) +
        ∑ e ∈ (sameBase d s).filter (d < ·), price m k e := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  rw [ramMean,valuationSum,Nat.cast_add,Nat.cast_sum,add_mul,add_div,score,add_assoc,
    add_right_inj,sum_mul,sum_div,sameBase,sum_filter,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hne : e ≠ d := by rintro rfl; contradiction
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ramification]
  by_cases hp : d.minFac = e.minFac
  · rcases lt_or_gt_of_ne hne with h|h
    · simp only [hp,if_true,h,if_false,not_lt.mpr h.le,add_zero]
      ring
    · simp only [hp,if_true,h,if_false,not_lt.mpr h.le,zero_add,price]
      rw [mul_assoc,mul_div_cancel_left₀ _ hφ.ne']
  · simp [hp]

theorem twenty_nine (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : IsPrimePow d) (hn : d ∉ s) :
    meanLog d (pad m k s) =
      score k d + (∑ e ∈ (sameBase d s).filter (· < d),
        (e.totient:ℝ) * ((mult m k e:ℝ)+1) / d.totient * Real.log d.minFac) +
        ∑ e ∈ (sameBase d s).filter (d < ·), price m k e := by
  rw [meanLog_eq hm hk ha hs ht hd hn,ramMean_eq m k hd hn]

end
end Arithmetic
