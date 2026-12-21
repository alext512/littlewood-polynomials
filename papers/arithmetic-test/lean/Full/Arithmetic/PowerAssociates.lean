import Arithmetic.AssociatedAt

/-! Prime-power cyclotomic factors evaluated at primitive roots.
The multiplicity is φ(e) for smaller powers, φ(d) for larger ones. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {p i j d e : ℕ} {z w : ℂ}

theorem prime_associate (hd : IsPrimePow d) (hz : IsPrimitiveRoot z d) :
    AssociatedAt z (d.minFac:ℂ) ((1-z)^d.totient) := by
  have he : eval (1:ℂ) (cyclotomic d ℂ) = d.minFac := by
    obtain ⟨p,i,hp,rfl⟩ := power_cases hd
    letI : Fact p.Prime := ⟨hp⟩
    rw [eval_one_cyclotomic_prime_pow,minFac_pow_succ hp]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz,eval_prod] at he
  simp only [eval_sub,eval_X,eval_C] at he
  rw [← he,← Complex.card_primitiveRoots,← prod_const]
  exact AssociatedAt.prod fun _ hw =>
    (AssociatedAt.differences hz ((mem_primitiveRoots hd.pos).mp hw) hd.pos).symm

theorem lower_difference (hp : p.Prime) (hji : j < i) (hj : 0 < j)
    (hz : IsPrimitiveRoot z (p^i)) (hw : IsPrimitiveRoot w (p^j)) :
    AssociatedAt z (z-w) (1-z) := by
  letI : NeZero (p^i) := ⟨(pow_pos hp.pos i).ne'⟩
  have he := (hw.pow_eq_one_iff_dvd (p^i)).mpr (pow_dvd_pow _ hji.le)
  obtain ⟨t,_,ht⟩ := hz.eq_pow_of_pow_eq_one he
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun hi => by
    rw [hi,pow_zero] at ht
    exact hw.ne_one (one_lt_pow₀ hp.one_lt hj.ne') ht.symm
  have hpt : p ∣ t := by
    have hh := hw.pow_eq_one
    rw [← ht,← pow_mul,hz.pow_eq_one_iff_dvd] at hh
    have hg : p^(j+1) ∣ t*p^j := (pow_dvd_pow p hji).trans hh
    rw [pow_succ'] at hg
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos _) hg
  have hc : Nat.Coprime (t-1) (p^i) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (by rwa [Nat.sub_add_cancel ht0]))
  have hv := (AssociatedAt.differences hz (hz.pow_of_coprime _ hc) (pow_pos hp.pos _)).symm
  have h := (AssociatedAt.unit hz (pow_pos hp.pos i)).mul hv
  rwa [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel ht0,ht,one_mul] at h

theorem lower_associate (hp : p.Prime) (hji : j < i) (hj : 0 < j)
    (hz : IsPrimitiveRoot z (p^i)) :
    AssociatedAt z (eval z (cyclotomic (p^j) ℂ)) ((1-z)^(p^j).totient) := by
  have he := pow_pos hp.pos j
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp _ he.ne'),eval_prod,
    ← Complex.card_primitiveRoots,← prod_const]
  apply AssociatedAt.prod
  intro w hw
  rw [eval_sub,eval_X,eval_C]
  exact lower_difference hp hji hj hz ((mem_primitiveRoots he).mp hw)

theorem higher_eval (hp : p.Prime) (hij : i < j) (hz : IsPrimitiveRoot z (p^i)) :
    eval z (cyclotomic (p^j) ℂ) = p := by
  obtain _|j := j
  · omega
  have he := (hz.pow_eq_one_iff_dvd (p^j)).mpr (pow_dvd_pow _ (by omega))
  rw [cyclotomic_prime_pow_eq_geom_sum hp,eval_finset_sum]
  simp [he]

end
end Arithmetic
