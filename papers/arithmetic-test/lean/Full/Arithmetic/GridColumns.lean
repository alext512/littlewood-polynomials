import Arithmetic.GridRows

/-! Equivalence of the integer columns with all conjugate evaluations.
For each fixed derivative degree, test divisibility of the weighted word
by one cyclotomic polynomial. This avoids choosing an inverse matrix. -/
namespace Arithmetic.Grid
open Finset Polynomial
open scoped Classical
noncomputable section

variable {m n k b d : ℕ} {s : Finset ℕ}

def weighted (n h : ℕ) (w : ℕ → ℂ) := wordPoly ℂ n (fun j => w j * (j:ℂ)^h)

theorem weighted_eval (n h : ℕ) (w : ℕ → ℂ) (z : ℂ) :
    eval z (weighted n h w) = pair (wordPoly ℂ n w) z h := by
  rw [weighted,wordPoly,eval_finset_sum,pair_word]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem weighted_coeff (d n h i : ℕ) (w : ℕ → ℂ) :
    (weighted n h w %ₘ cyclotomic d ℂ).coeff i =
      dot n w (fun j => (entry d h i j:ℂ)) := by
  rw [weighted,coeff_mod_word,dot]
  apply sum_congr rfl
  intro j _
  have he := coord_map (cyclotomic.monic d ℤ) toC j i
  rw [map_cyclotomic] at he
  rw [he,entry]
  push_cast
  rw [mul_assoc]
  rfl

theorem column_at (hd : 0 < d) (n h : ℕ) (w : ℕ → ℂ) :
    (∀ i : Fin d.totient, dot n w (fun j => (entry d h i j:ℂ)) = 0) ↔
      ∀ z : ℂ, IsPrimitiveRoot z d → pair (wordPoly ℂ n w) z h = 0 := by
  simp only [← weighted_coeff,← weighted_eval]
  constructor
  · intro hx z hz
    have hu : cyclotomic d ℂ ∣ weighted n h w - 0 := by
      apply rem_ext (cyclotomic.monic d ℂ)
      intro i
      simpa using hx ⟨i.val,by simpa only [natDegree_cyclotomic] using i.isLt⟩
    rw [sub_zero] at hu
    exact (hz.isRoot_cyclotomic hd).dvd hu
  · intro hx i
    rw [(modByMonic_eq_zero_iff_dvd (cyclotomic.monic d ℂ)).mpr
      (cyclo_dvd_values hd hx),coeff_zero]

theorem complex_dvd (hs : Roster m k s) (b n : ℕ) (w : ℕ → ℂ) :
    (product m k b s).map toC ∣ wordPoly ℂ n w ↔
      ∀ t : Row m k b s, dot n w (fun j => (columns t j:ℂ)) = 0 := by
  rw [wave_dvd hs]
  simp only [wave_dot]
  constructor
  · intro hx t
    have hd := hs.index t.1.property
    apply (column_at hd n t.2.1 w).mpr _ t.2.2
    exact fun z hz => hx ⟨t.1,t.2.1,⟨z,(mem_primitiveRoots hd).mpr hz⟩⟩
  · intro hx t
    have hd := hs.index t.1.property
    exact (column_at hd n t.2.1 w).mp (fun i => hx ⟨t.1,t.2.1,i⟩)
      _ ((mem_primitiveRoots hd).mp t.2.2.property)

theorem columns_recurs (hs : Roster m k s) (b : ℕ) (u : ℕ → ℝ) :
    Recurs n ((product m k b s).map toReal) u ↔
      InSpan n (fun t : Row m k b s => fun j => (columns t j:ℝ)) u := by
  rw [← recurs_map rC,rC_toReal,span_cast]
  exact recurs_span (complex_dvd hs b n)

theorem embedding (hs : Roster m k s) (b : ℕ) (u : ℕ → ℝ) :
    InSpan n (fun t : Row m k b s => fun j => (columns t j:ℝ)) u ↔
      InSpan n (fun t : Wave m k b s => waves t) (fun j => (u j:ℂ)) := by
  rw [← columns_recurs hs,real_waves hs]

theorem integer_dvd (hs : Roster m k s) (b n : ℕ) (w : ℕ → ℤ) :
    product m k b s ∣ wordPoly ℤ n w ↔
      ∀ t : Row m k b s, ∑ j ∈ range n, w j * columns t j = 0 := by
  rw [← map_dvd_map toC Int.cast_injective (product_monic _ _ _ _),word_map,
    complex_dvd hs]
  apply forall_congr'
  intro t
  change (∑ j ∈ range n, (w j:ℂ) * (columns t j:ℂ)) = 0 ↔ _
  exact_mod_cast Iff.rfl

theorem real_dvd (hs : Roster m k s) (b n : ℕ) (w : ℕ → ℝ) :
    (product m k b s).map toReal ∣ wordPoly ℝ n w ↔
      ∀ t : Row m k b s, ∑ j ∈ range n, w j * (columns t j:ℝ) = 0 := by
  rw [← map_dvd_map rC Complex.ofReal_injective ((product_monic _ _ _ _).map toReal),
    rC_toReal,word_map,complex_dvd hs]
  apply forall_congr'
  intro t
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_zero]
    using (@Complex.ofReal_inj (∑ j ∈ range n, w j * (columns t j:ℝ)) 0)

end
end Arithmetic.Grid
