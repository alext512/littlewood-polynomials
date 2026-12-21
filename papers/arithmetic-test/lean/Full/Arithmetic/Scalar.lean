import Arithmetic.Ideal

/-! The integer scalar in §12. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {a b d e g k p : ℕ}

theorem scalar_multiple (he : 0 < e) (hp : 1 < p)
    (h : d*p ∣ e) : ScalarIn (cyclotomic d ℤ) (cyclotomic e ℤ) p := by
  obtain ⟨r,hr⟩ := h
  have heq : e = (d*r)*p := by rw [hr]; ring
  have hg : d*r ∣ e := ⟨p,heq⟩
  have hg0 : 0 < d*r := Nat.pos_of_dvd_of_pos hg he
  have hn : ¬e ∣ d*r := fun h' => by
    have := Nat.le_of_dvd hg0 h'
    have lt : d*r < e := by rw [heq]; exact lt_mul_of_one_lt_right hg0 hp
    omega
  have hdg : cyclotomic d ℤ ∣ (X^(d*r)-1) :=
    (cyclotomic.dvd_X_pow_sub_one d ℤ).trans (pow_one_sub_dvd_pow_mul_sub_one X d r)
  have hc := cyclo_dvd_geom he hg hn
  rw [show e / (d*r) = p by rw [heq,Nat.mul_div_cancel_left _ hg0]] at hc
  apply ScalarIn.of_right _ hc
  apply scalar_iff.mpr
  refine ⟨1,?_⟩
  rw [mul_one,← neg_sub]
  exact dvd_neg.mpr (hdg.trans (geom_at _ _))

theorem scalar_same (hp : p.Prime) (ha : a ≠ b) :
    ScalarIn (cyclotomic (p^a) ℤ) (cyclotomic (p^b) ℤ) p := by
  have hd := pow_pos hp.pos a
  have he := pow_pos hp.pos b
  rcases lt_or_gt_of_ne ha with h|h
  · exact scalar_multiple he hp.one_lt (by rw [← pow_succ]; exact pow_dvd_pow _ h)
  · exact (scalar_multiple hd hp.one_lt (by rw [← pow_succ]; exact pow_dvd_pow _ h)).swap

theorem scalar_cross (hd : IsPrimePow d) (he : IsPrimePow e) (hne : d.minFac ≠ e.minFac) :
    IsCoprime (cyclotomic d ℤ) (cyclotomic e ℤ) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  obtain ⟨q,j,hq,rfl⟩ := power_cases he
  rw [minFac_pow_succ hp,minFac_pow_succ hq] at hne
  refine coprime_incomparable hd.pos he.pos ?_ ?_
  · intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans h)))
  · intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans h))).symm

theorem scalar_cyclo (hd : IsPrimePow d) (he : IsPrimePow e) (hne : d ≠ e) :
    ScalarIn (cyclotomic d ℤ) (cyclotomic e ℤ) (if d.minFac = e.minFac then d.minFac else 1) := by
  split_ifs with hp
  · obtain ⟨p,i,hi,rfl⟩ := power_cases hd
    obtain ⟨q,j,hj,rfl⟩ := power_cases he
    rw [minFac_pow_succ hi,minFac_pow_succ hj] at hp
    subst q
    rw [minFac_pow_succ hi]
    exact scalar_same hi fun h => hne (congrArg (p ^ ·) h)
  · exact scalar_one_iff.mpr (scalar_cross hd he hp)

theorem scalar_first (hd : IsPrimePow d) :
    ScalarIn (cyclotomic d ℤ) ((X-1)^d.totient) d.minFac := by
  letI : NeZero d := ⟨hd.ne_zero⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne_zero
  have h : eval (1:ℂ) (cyclotomic d ℂ) = d.minFac := by
    obtain ⟨p,i,hp,rfl⟩ := power_cases hd
    letI : Fact p.Prime := ⟨hp⟩
    rw [eval_one_cyclotomic_prime_pow,minFac_pow_succ hp]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C] at h
  have e (w : ℂ) (hw : w ∈ primitiveRoots d ℂ) :
      ∃ U : ℤ[X], (z-1)*aeval z U = 1-w := by
    obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_primitiveRoots hd.pos).mp hw).pow_eq_one
    refine ⟨-ones ℤ i,?_⟩
    have he := congrArg (aeval z) (geom_sum_mul (X:ℤ[X]) i)
    simp only [map_mul,_root_.map_sub,_root_.map_pow,aeval_X,map_one] at he
    rw [ones,_root_.map_neg,mul_neg,mul_comm,he,neg_sub]
  choose! U hU using e
  apply scalar_iff.mpr
  refine ⟨∏ w ∈ primitiveRoots d ℂ, U w, (cyclo_dvd_iff hd.pos hz _).mpr ?_⟩
  rw [_root_.map_sub,map_natCast,map_mul,_root_.map_pow,_root_.map_sub,aeval_X,map_one,
    _root_.map_prod,sub_eq_zero,← h,← Complex.card_primitiveRoots d,← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun w hw => (hU w hw).symm

theorem scalar_first_pow (hd : IsPrimePow d) (k : ℕ) :
    ScalarIn (cyclotomic d ℤ) ((X-1)^k) (d.minFac ^ (k / d.totient + 1)) := by
  have h := (scalar_first hd).pow (k / d.totient + 1)
  rw [← pow_mul] at h
  refine h.of_right (pow_dvd_pow _ ?_)
  rw [mul_add,mul_one]
  have := Nat.mod_add_div k d.totient
  have := Nat.mod_lt k (Nat.totient_pos.mpr hd.pos)
  omega

end
end Arithmetic
