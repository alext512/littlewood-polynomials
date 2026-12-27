import Arithmetic.Words

/-! Reciprocity and the requested sign. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n d k : ℕ} {u : Obstruction.Word} {P Q : ℤ[X]}

def revHom : ℤ[X] →* ℤ[X] where
  toFun := reverse
  map_mul' := reverse_mul_of_domain
  map_one' := by simpa using reverse_C (1:ℤ)

theorem reverse_difference (n : ℕ) :
    (X^n - 1 : ℤ[X]).reverse = -(X^n - 1) := by
  have hd : (X^n - 1 : ℤ[X]).natDegree = n := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := n) (r := (1:ℤ)))
  rw [reverse,hd,reflect_sub,reflect_one,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]
  ring

theorem reverse_primePower (hd : IsPrimePow d) :
    (cyclotomic d ℤ).reverse = cyclotomic d ℤ := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  letI : Fact p.Prime := ⟨hp⟩
  have h := cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p i
  have hn : (X^(p^i)-1 : ℤ[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (show 0 < p^i from pow_pos hp.pos _) (1:ℤ)
  have e := congrArg reverse h
  rw [reverse_mul_of_domain,reverse_difference,reverse_difference,mul_neg,neg_inj] at e
  exact mul_right_cancel₀ hn (e.trans h.symm)

theorem reverse_product (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ d ∈ s, IsPrimePow d) :
    (∏ d ∈ s, cyclotomic d ℤ ^ f d).reverse = ∏ d ∈ s, cyclotomic d ℤ ^ f d := by
  change revHom _ = _
  rw [map_prod]
  refine prod_congr rfl fun d hd => ?_
  rw [_root_.map_pow]
  exact congrArg (· ^ f d) (reverse_primePower (hs d hd))

theorem reverse_list (s : Finset ℕ) (hs : ∀ d ∈ s, IsPrimePow d) :
    (listPoly s).reverse = listPoly s := by
  simpa only [listPoly,pow_one] using reverse_product s (fun _ => 1) hs

theorem list_monic (s : Finset ℕ) : (listPoly s).Monic :=
  monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ

theorem order_monic (hm : 0 < m) (hk : k ≤ 2 * block m) : (orderPoly m k).Monic := by
  rw [orderPoly_retained hm hk zero_lt_one le_rfl]
  have hl : (X-1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  exact (hl.pow k).mul (monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _)

theorem reverse_order (hm : 0 < m) (hk : k ≤ 2 * block m) :
    (orderPoly m k).reverse = C ((-1 : ℤ)^k) * orderPoly m k := by
  have h : revHom (X-1) = -(X-1) := by simpa [revHom] using reverse_difference 1
  rw [orderPoly_retained hm hk zero_lt_one le_rfl,reverse_mul_of_domain,
    reverse_product (retained m k 1) _ (fun _ hd => powers_primePow hd)]
  change revHom ((X-1)^k) * _ = _
  rw [_root_.map_pow,h,_root_.map_pow,map_neg,map_one,neg_eq_neg_one_mul (X-1 : ℤ[X]),mul_pow,mul_assoc]

theorem word_reflect {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R) :
    reflect (n-1) (wordPoly R n w) = wordPoly R n (fun i => w (n-1-i)) := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i < n
  · rw [revAt_le (by omega),word_coeff _ (by omega),word_coeff _ hi]
  · by_cases hp : n = 0
    · simp [wordPoly,hp]
    rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt
      ((word_degree n w).trans_lt (by omega)),coeff_eq_zero_of_natDegree_lt
      ((word_degree n _).trans_lt (by omega))]

theorem mirror_reverse (hn : 0 < n) (hu : Obstruction.Signs n u) (h : Mirror n k u) :
    (Obstruction.polynomial n u).reverse = C ((-1:ℤ)^k) * Obstruction.polynomial n u := by
  rw [reverse,(signs_degree hn hu).2]
  change reflect (n-1) (wordPoly ℤ n u) = _ * wordPoly ℤ n u
  rw [word_reflect,wordPoly,wordPoly,mul_sum]
  exact sum_congr rfl fun i hi => by
    simp only [h i (mem_range.mp hi),map_mul,mul_assoc]

theorem quotient_mirror (hn : 0 < n) (hu : Obstruction.Signs n u) (h : Mirror n k u)
    (hp : P.reverse = C ((-1:ℤ)^k) * P) (hq : Obstruction.polynomial n u = P * Q)
    (V : ℤ[X]) : ClassMirror V Q (n-1-P.natDegree) := by
  obtain ⟨nz,hg⟩ := signs_degree hn hu
  rw [hq] at nz hg
  have pn := left_ne_zero_of_mul nz
  have qn := right_ne_zero_of_mul nz
  rw [natDegree_mul pn qn] at hg
  have he := mirror_reverse hn hu h
  rw [hq,reverse_mul_of_domain,hp,← mul_assoc] at he
  have hs : C ((-1:ℤ)^k) * P ≠ 0 := mul_ne_zero (by simp) pn
  have hQ := mul_left_cancel₀ hs he
  rw [ClassMirror,hQ,show n-1-P.natDegree = Q.natDegree by omega,sub_self]
  exact dvd_zero _

end
end Arithmetic
