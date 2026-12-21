import Sw.Primitive

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {c e d p k : ℕ}

theorem Pays.swap (h : Pays d (phi e) k) : Pays e (phi d) k := by
  obtain ⟨T,Q,hQ⟩ := h
  exact ⟨Q,T,by rw [← hQ,sub_sub_cancel]⟩

theorem cross_price (he : 0 < e) (hd : 0 < d) (ne : ¬ e ∣ d) (h : e ∣ k*d) :
    Pays d (phi e) k := by
  apply Pays.weaken (G := layer k d)
  · refine ⟨1,?_⟩
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [mul_one,point hd hz,map_sub,layer,map_sum,aeval_C]
    simp [map_pow,aeval_X,pow_mul,hz.pow_eq_one]
  · have hz := Complex.isPrimitiveRoot_exp e he.ne'
    have hne := mt (hz.pow_eq_one_iff_dvd d).mp ne
    rw [point he hz]
    have eq := congrArg (aeval (Complex.exp (2 * Real.pi * Complex.I / e))) (layer_identity k d)
    rw [map_mul,map_sub,map_one,map_pow,aeval_X,map_sub,map_one,map_pow,aeval_X,
      (hz.pow_eq_one_iff_dvd _).mpr h,sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne)

theorem incomparable (he : 0 < e) (hd : 0 < d) (u : ¬ e ∣ d) (v : ¬ d ∣ e) :
    Pays d (phi e) 1 := by
  have bridge {a b : ℕ} (_h : 0 < b) : a ∣ (a/a.gcd b)*b := by
    obtain ⟨m,hm⟩ := Nat.gcd_dvd_right a b
    refine ⟨m,?_⟩
    conv_lhs => rhs; rw [hm]
    rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  have l := cross_price he hd u (bridge hd)
  have r := (cross_price hd he v (bridge he)).swap
  rw [Nat.gcd_comm d] at r
  exact l.combine r (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d he))

theorem upper_price (hd : 0 < d) (he : 0 < e) (eq : e=d*c)
    (val : (cyclotomic c ℂ).eval 1 = p) :
    Pays d (phi e) p := by
  apply Pays.weaken (G := (phi c).comp (X^d))
  · refine ⟨1,?_⟩
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [mul_one,point hd hz,map_sub,aeval_comp,map_pow,aeval_X,hz.pow_eq_one,aeval_C]
    simpa [phi,aeval_def,eval₂_eq_eval_map] using sub_eq_zero.mpr val.symm
  · have hz := Complex.isPrimitiveRoot_exp e he.ne'
    rw [point he hz,aeval_comp,map_pow,aeval_X,phi]
    simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using
      (IsPrimitiveRoot.pow he hz eq).isRoot_cyclotomic (by nlinarith)

end
end Shortest.Frequency
