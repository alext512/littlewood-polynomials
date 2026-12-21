import Arithmetic.InterpolationCost

/-! Average the corrected means if needed, preserving the uniform
small change, the entire list, and the original integer lift. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
noncomputable section

variable {m n k : ℕ} {a η c : ℝ} {w : ℕ → ℝ} {D G : ℤ[X]} {r : Bool} {B : ℝ[X]}

theorem average_change (hw : Reflects n k w) (i : ℕ) :
    (average k (n-1) (wordPoly ℝ n w+B)).coeff i - (wordPoly ℝ n w).coeff i =
      (average k (n-1) B).coeff i := by
  rw [← coeff_sub,average,average,turn_add,word_reflects hw]
  congr 1
  have he : C ((2:ℝ)⁻¹) * 2 = 1 := by
    rw [← _root_.map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  linear_combination wordPoly ℝ n w * he

theorem corrected (hm : Regular m) (hn : InBlock m n) (hk : k ≤ cap m)
    (hD : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D)
    (hr : r = true → Reflects n k w)
    (hB : B.natDegree < n)
    (hb : (strongPoly m k).map toReal ∣ wordPoly ℝ n w+B-D.map toReal)
    (hc : ∀ i, |B.coeff i| ≤ c) :
    ∃ v : ℕ → ℝ, (∀ i < n, |v i - w i| ≤ c) ∧ (r = true → Reflects n k v) ∧
      (strongPoly m k).map toReal ∣ wordPoly ℝ n v-D.map toReal := by
  have hn0 := hn.pos
  have hg := hm.ge
  have hl := (natDegree_add_le _ _).trans (max_le (word_degree n w) (show B.natDegree ≤ n-1 by omega))
  by_cases hh : r = true
  · have hk' : k ≤ 2*block m := (hm.room.order_le hk).trans (by omega)
    have hu : 2*D = D+turn k (n-1) D := by rw [hD.2.2.2 hh,two_mul]
    refine ⟨(average k (n-1) (wordPoly ℝ n w+B)).coeff,?_,fun _ => average_reflects _ _ _,?_⟩
    · intro i hi
      rw [← word_coeff w hi,average_change (hr hh)]
      exact average_bound _ _ hc i
    · rw [word_of_coeff hn0 (average_degree k hl)]
      exact average_match (table_monic (order_monic (by omega) hk') (list_monic _))
        (table_reciprocal (reverse_order (by omega) hk')
          (reverse_list _ fun _ hi => powers_primePow hi)) hD.1 hl hu hb
  · refine ⟨(wordPoly ℝ n w+B).coeff,?_,fun h => (hh h).elim,by rwa [word_of_coeff hn0 hl]⟩
    intro i hi
    rw [coeff_add,word_coeff _ hi,add_sub_cancel_left]
    exact hc i

end
end Arithmetic.Legendre
