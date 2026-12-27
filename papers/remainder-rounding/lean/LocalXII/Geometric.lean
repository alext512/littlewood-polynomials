import LocalXII.RowsE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {s p t D i a : ℕ}

theorem pp_rep (hp : IsPrimePow s) : ∃ a : ℕ, s = s.minFac^(a+1) := by
  obtain ⟨p,a,h,rfl⟩ := power_cases hp
  exact ⟨a,by rw [minFac_pow_succ h]⟩

theorem upper_fee (pp : IsPrimePow s) (i : ℕ) :
    upCost s (s*s.minFac^(i+1)) ≤ Real.log s.minFac / 2^(i+1) := by
  have hp := Nat.minFac_prime pp.ne_one
  have power : IsPrimePow (s.minFac^(i+1)) :=
    ⟨s.minFac,i+1,hp.prime,Nat.succ_pos _,rfl⟩
  have φ : (s*s.minFac^(i+1)).totient = s.totient * s.minFac^(i+1) := by
    obtain ⟨p,a,pr,rfl⟩ := power_cases pp
    rw [minFac_pow_succ pr,← pow_add,← add_assoc, Nat.totient_prime_pow_succ pr,
      Nat.totient_prime_pow_succ pr, pow_add]
    ring
  have pos : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr pp.pos
  rw [upCost,downCost,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ pp.pos,
    ArithmeticFunction.vonMangoldt_apply,if_pos power,minFac_pow_succ hp,φ,Nat.cast_mul,
    Nat.cast_pow,← div_div_eq_mul_div, mul_div_cancel_left₀ _ pos.ne']
  gcongr
  exact_mod_cast hp.two_le

theorem series_half (x : ℝ) (D : ℕ) :
    ∑ i ∈ range D, x / 2^(i+1) = x - x/2^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

theorem higher_sum (pp : IsPrimePow s) (A : Finset ℕ)
    (ht : ∀ t ∈ A, IsPrimePow t) (hd : ∀ t ∈ A, t ≤ D) :
    ∑ t ∈ A, upCost s t ≤ Real.log s.minFac := by
  let f (i : ℕ) := s*s.minFac^(i+1)
  have incl (i : ℕ) (hi : i ∈ A) (ne : upCost s i ≠ 0) : i ∈ (range D).image f := by
    have dn : downCost i s ≠ 0 := by intro z; simp [upCost,z] at ne
    obtain ⟨dv,pp'⟩ := down_iff.mp dn
    obtain ⟨j,hj⟩ := pp_rep pp'
    rw [same_base pp' (ht i hi) (Nat.div_dvd_of_dvd dv),← same_base pp (ht i hi) dv] at hj
    have jj : j+1 < i/s := by
      conv_rhs => rw [hj]
      exact Nat.lt_pow_self (Nat.minFac_prime pp.ne_one).one_lt
    exact mem_image.mpr ⟨j,mem_range.mpr (by have := (Nat.div_le_self i s).trans (hd i hi); omega),
      show s * s.minFac^(j+1) = i by rw [← hj,Nat.mul_div_cancel' dv]⟩
  have sub : A.filter (fun t => t ∈ (range D).image f) ⊆ (range D).image f :=
    fun i hi => (mem_filter.mp hi).2
  rw [← sum_filter_of_ne incl]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => up_nonneg _ _)).trans ?_
  have inj : Function.Injective f := by
    intro i j h
    have e := Nat.eq_of_mul_eq_mul_left pp.pos h
    exact Nat.succ.inj (Nat.pow_right_injective (Nat.minFac_prime pp.ne_one).one_lt e)
  rw [sum_image inj.injOn]
  refine (sum_le_sum (s:=range D) (fun i _ => upper_fee pp i)).trans ?_
  rw [series_half]
  exact sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) (by positivity))

end Spec

end
end LocalXII
