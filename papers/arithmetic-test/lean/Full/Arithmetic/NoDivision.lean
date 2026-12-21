import Arithmetic.DenseChecks
import Arithmetic.Lift

/-! No division is performed when the degree of PV reaches the length.
Here the prescribed real word is itself integral, coefficient by coefficient. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {n k : ℕ} {s : Finset ℕ} {P V G : ℤ[X]} {r : Bool} {w : ℕ → ℝ}

theorem clear_remainder {R : Type} [CommRing R] [Nontrivial R] {p q : R[X]}
    (hq : q.Monic) (h : p.natDegree < q.natDegree) : p %ₘ q = p := by
  apply (modByMonic_eq_self_iff hq).mpr
  rw [degree_eq_natDegree hq.ne_zero]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem Realizes.exact_data (hn : 0 < n) (hp : P.Monic) (hv : V.Monic)
    (hd : n ≤ (P*V).natDegree) (hg : G.natDegree < V.natDegree)
    (h : Realizes n P V G w) :
    wordPoly ℝ n w = (P*G).map toReal ∧ (P*G).natDegree ≤ n-1 ∧
      ∀ j < n, w j = ((P*G).coeff j:ℝ) := by
  have he := (Realizes.remainder_iff hp hv).mp h
  have hw : (wordPoly ℝ n w).natDegree < ((P*V).map toReal).natDegree := by
    rw [(hp.mul hv).natDegree_map]
    exact (word_degree n w).trans_lt (by omega)
  have ht : ((P*G).map toReal).natDegree < ((P*V).map toReal).natDegree := by
    rw [(hp.mul hv).natDegree_map,natDegree_mul hp.ne_zero hv.ne_zero]
    exact natDegree_map_le.trans_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_left hg _))
  rw [clear_remainder ((hp.mul hv).map toReal) hw,clear_remainder ((hp.mul hv).map toReal) ht] at he
  refine ⟨he,?_,?_⟩
  · have hi : Function.Injective toReal := Int.cast_injective
    rw [← natDegree_map_eq_of_injective hi,← he]
    exact word_degree _ _
  · intro j hj
    rw [← word_coeff w hj,he,coeff_map]
    rfl

theorem Parity.exact_word (ha : Parity n P V G) (hn : 0 < n) (hp : P.Monic) (hv : V.Monic)
    (hd : n ≤ (P*V).natDegree) (he : (P*G).natDegree ≤ n-1) :
    (P*G).map modTwo = ones (ZMod 2) n := by
  have hh := Machine.single_parity.mp ha
  have hu : (ones ℤ n).map modTwo = ones (ZMod 2) n := by
    rw [← word_const,word_map]
    simp only [map_one,word_const]
  rw [Polynomial.map_sub,hu] at hh
  apply sub_eq_zero.mp
  by_contra ht
  have h := natDegree_le_of_dvd hh ht
  rw [(hp.mul hv).natDegree_map] at h
  have h₀ := (natDegree_sub_le ((P*G).map modTwo) _).trans
    (max_le (natDegree_map_le.trans he) (ones_exact (ZMod 2) hn).2.le)
  exact (not_le_of_gt (show n-1 < n by omega)) ((hd.trans h).trans h₀)

theorem exact_representative (hn : 0 < n) (hp : P.Monic)
    (hrev : P.reverse = C ((-1:ℤ)^k) * P) (hs : ∀ i ∈ s, 0 < i)
    (hd : n ≤ (P * listPoly s).natDegree)
    (ha : Admissible n r P (listPoly s) G) (hw : Realizes n P (listPoly s) G w) :
    let A := G %ₘ listPoly s
    wordPoly ℝ n w = (P*A).map toReal ∧ Lift n k r P (listPoly s) G (P*A) ∧
      ∀ j < n, w j = ((P*A).coeff j:ℝ) := by
  let V := listPoly s
  let A := G %ₘ V
  have hv : V.Monic := list_monic s
  have hp' := ha.1.degree hn hp
  have hd' : n ≤ P.natDegree + V.natDegree := by rwa [natDegree_mul hp.ne_zero hv.ne_zero] at hd
  have hA : A.natDegree < V.natDegree :=
    natDegree_modByMonic_lt _ hv (hv.natDegree_pos.mp (by omega))
  have hg : V ∣ G - A := by
    rw [show A = G %ₘ V from rfl,modByMonic_eq_sub_mul_div _ hv,sub_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨he,hP,hc⟩ := Realizes.exact_data hn hp hv hd hA (hw.replace hg)
  have hb := (ha.1.replace hg).exact_word hn hp hv hd hP
  refine ⟨he,⟨hP,hb,?_,?_⟩,hc⟩
  · rw [← mul_sub]
    exact mul_dvd_mul_left _ (by simpa using dvd_neg.mpr hg)
  · intro hr
    have hl : A.natDegree ≤ n-1-P.natDegree := by
      by_cases h : A = 0
      · simp [h]
      rw [natDegree_mul hp.ne_zero h] at hP
      omega
    have hm := (classMirror_congr hs hg).mp (ha.2 hr)
    have hh := hm.dvd_diff hs hl
    have hfixed : reflect (n-1-P.natDegree) A = A := by
      apply Eq.symm
      apply sub_eq_zero.mp
      by_contra hx
      have hh' := (natDegree_le_of_dvd hh hx).trans
        ((natDegree_sub_le _ _).trans (max_le hl (reflect_le hl)))
      change V.natDegree ≤ _ at hh'
      omega
    rw [turn_mul hrev (by omega) hl,hfixed]

end
end Arithmetic
