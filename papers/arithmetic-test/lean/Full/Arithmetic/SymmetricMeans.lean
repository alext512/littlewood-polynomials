import Arithmetic.ComponentInitial
import Arithmetic.Average

/-! Initial symmetrization of the chosen means in their original class.
The representative G has no degree restriction. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {P V G H : ℤ[X]} {r : Bool} {w : ℕ → ℝ}

theorem Realizes.average_of_lift (hn : 0 < n) (hp : (P*V).Monic)
    (hr : (P*V).reverse = C ((-1:ℤ)^k)*(P*V)) (hl : Lift n k true P V G H)
    (h : Realizes n P V G w) :
    Realizes n P V G (average k (n-1) (wordPoly ℝ n w)).coeff := by
  have hw := word_degree n w
  have he := Polynomial.map_dvd toReal hl.2.2.1
  rw [Polynomial.map_sub] at he
  have hd : (P*V).map toReal ∣ wordPoly ℝ n w - H.map toReal := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h he
  have hb := (natDegree_sub_le (wordPoly ℝ n w) (H.map toReal)).trans
    (max_le hw (natDegree_map_le.trans hl.1))
  have hh := turn_dvd (cast_reverse hp hr) hb hd k
  rw [turn_sub,← turn_map,hl.2.2.2 rfl] at hh
  have ht := dvd_mul_of_dvd_right (dvd_add hd hh) (C ((2:ℝ)⁻¹))
  have h2 : C ((2:ℝ)⁻¹) * (2:ℝ[X]) = 1 := by
    rw [← _root_.map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rw [← add_sub_add_comm,← two_mul,mul_sub,← mul_assoc,h2,one_mul] at ht
  rw [Realizes,word_of_coeff hn (average_degree k hw)]
  simpa only [sub_add_sub_cancel] using dvd_add ht he

theorem Success.means (hm : Room m) (hn : InBlock m n) (ha : Allowed m a)
    (h : Success m n k r a c G) :
    ∃ W A w, Initial n k r (orderPoly m k) (listPoly (retained m k a)) G W A ∧
      (∀ j < n, |w j| ≤ c) ∧ (r = true → Reflects n k w) ∧
      Realizes n (orderPoly m k) (listPoly (retained m k a)) G w := by
  have he := hm.1
  have hs := retained_sub_extra (k := k) (by omega) ha.1
  have hk : k ≤ 2*block m := (hm.order_le h.2.1).trans (by omega)
  have hp := order_monic (by omega : 0 < m) hk
  obtain ⟨W,A,hi⟩ := Component.twenty_six hn.pos hp (reverse_order (by omega) hk)
    (Component.Complete.retained_list (by omega) h.1 ((eps_pos (by omega : 2 ≤ m)).trans_le ha.1))
    (hm.grade hn h.2.1 hs) h.2.2.1
  obtain ⟨w,hw,hg⟩ := h.2.2.2
  by_cases hr : r = true
  · subst r
    have hc (j : ℕ) : |(wordPoly ℝ n w).coeff j| ≤ c := by
      by_cases hj : j < n
      · rw [word_coeff _ hj]; exact hw j hj
      · rw [coeff_eq_zero_of_natDegree_lt ((word_degree n w).trans_lt
          (by have := hn.pos; omega)),abs_zero]
        exact (abs_nonneg _).trans (hw 0 hn.pos)
    refine ⟨W,A,_,hi,fun i _ => average_bound _ _ hc i,fun _ => average_reflects _ _ _,
      hg.average_of_lift hn.pos (hp.mul (list_monic _)) (pad_reverse hm h.2.1 hs) hi.lift⟩
  · exact ⟨W,A,w,hi,hw,fun e => (hr e).elim,hg⟩

end
end Arithmetic
