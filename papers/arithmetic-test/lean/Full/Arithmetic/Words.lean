import Arithmetic.Lists

/-! Indexed sign words and polynomials. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {n k : ℕ} {u : Obstruction.Word} {r : Bool}

theorem signs_signs (f : Bits n) : Obstruction.Signs n (signs f) := by
  intro j hj
  rw [signs,dif_pos hj]
  split <;> simp

theorem signs_eq (f g : Bits n) (h : ∀ i < n, signs f i = signs g i) : f = g := by
  funext i
  have e := h i i.isLt
  simp only [signs,dif_pos i.isLt,Fin.eta] at e
  cases a : f i <;> cases b : g i <;> simp_all

theorem of_signs (hu : Obstruction.Signs n u) :
    ∃ f : Bits n, ∀ i < n, signs f i = u i := by
  refine ⟨fun i => decide (u i = 1),?_⟩
  intro i hi
  rcases hu i hi with a|a <;> simp [signs,hi,a]

section Word
variable {R S : Type} [CommRing R] [CommRing S]

theorem word_coeff (w : ℕ → R) {i : ℕ} (hi : i < n) :
    (wordPoly R n w).coeff i = w i := by
  rw [wordPoly,finset_sum_coeff,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ hji
    simp [coeff_X_pow,hji,hji.symm]

theorem word_degree (n : ℕ) (w : ℕ → R) :
    (wordPoly R n w).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

theorem word_map (f : R →+* S) (n : ℕ) (w : ℕ → R) :
    (wordPoly R n w).map f = wordPoly S n (fun i => f (w i)) := by
  simp only [wordPoly,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]

theorem word_const (R : Type) [CommRing R] (n : ℕ) :
    wordPoly R n (fun _ => 1) = ones R n := by simp [wordPoly,ones]

theorem word_exact_degree {w : ℕ → R} (hn : 0 < n) (hl : w (n-1) ≠ 0) :
    wordPoly R n w ≠ 0 ∧ (wordPoly R n w).natDegree = n-1 := by
  have h : (wordPoly R n w).coeff (n-1) ≠ 0 := by rw [word_coeff _ (by omega)]; exact hl
  exact ⟨fun e => h (by rw [e,coeff_zero]),(word_degree n w).antisymm (le_natDegree_of_ne_zero h)⟩

theorem ones_exact (R : Type) [CommRing R] [Nontrivial R] (hn : 0 < n) :
    ones R n ≠ 0 ∧ (ones R n).natDegree = n-1 := by
  rw [← word_const]
  exact word_exact_degree hn one_ne_zero

end Word

theorem signs_degree (hn : 0 < n) (hu : Obstruction.Signs n u) :
    Obstruction.polynomial n u ≠ 0 ∧ (Obstruction.polynomial n u).natDegree = n-1 := by
  apply word_exact_degree (w := u) hn
  rcases hu (n-1) (by omega) with a|a <;> simp [a]

theorem order_lt_length (hn : 0 < n) (hu : Obstruction.Signs n u)
    (ho : Obstruction.Order n u k) : k < n := by
  obtain ⟨nz,hg⟩ := signs_degree hn hu
  have e := natDegree_le_of_dvd (Symmetry.divisibility.mp ho) nz
  have hd : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  rw [natDegree_pow,hd,hg] at e
  omega

theorem sign_mod_two {a : ℤ} (ha : a = 1 ∨ a = -1) : modTwo a = 1 := by
  rcases ha with rfl|rfl
  · exact map_one _
  · rw [map_neg,map_one]; decide

theorem signs_parity (hs : Obstruction.Signs n u) :
    (Obstruction.polynomial n u).map modTwo = ones (ZMod 2) n := by
  change (wordPoly ℤ n u).map modTwo = _
  rw [word_map,← word_const]
  exact sum_congr rfl fun j hj => by simp only [sign_mod_two (hs j (mem_range.mp hj))]

theorem exact_atLeast (h : Exact n k r) : AtLeast n k r := by
  obtain ⟨f,ho,hf⟩ := h
  exact ⟨f,ho.1,hf⟩

theorem AtLeast.free_weaken {j : ℕ} (h : AtLeast n k r) (hj : j ≤ k) : AtLeast n j false := by
  obtain ⟨f,ho,_⟩ := h
  exact ⟨f,ho.weaken hj,fun e => Bool.noConfusion e⟩

theorem AtLeast.lt_length (hn : 0 < n) (h : AtLeast n k r) : k < n := by
  obtain ⟨f,ho,_⟩ := h
  exact order_lt_length hn (signs_signs f) ho

end
end Arithmetic
