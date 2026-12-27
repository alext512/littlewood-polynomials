import F167.Counting

/-! The exact quantitative implication, with both conventions and no asymptotic qualification. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D : ℕ} {a : ℕ → ℤ} {w : ℕ → ℝ} {f : Bits n}

theorem agrees_iff {P : ℤ[X]} (hp : P.Monic) :
    agrees P n a w ↔
      wordPoly ℝ n w %ₘ P.map toReal = ((wordPoly ℤ n a) %ₘ P).map toReal := by
  rw [agrees,← modByMonic_eq_zero_iff_dvd (hp.map toReal),sub_modByMonic,
    sub_eq_zero,map_modByMonic toReal hp]

theorem member_iff {P : ℤ[X]} (hp : P.Monic) :
    f ∈ allWords P n a ↔
      wordPoly ℤ n (signs f) %ₘ P = wordPoly ℤ n a %ₘ P := by
  simp only [allWords,mem_filter,mem_univ,true_and,represents,
    ← modByMonic_eq_zero_iff_dvd hp,sub_modByMonic,sub_eq_zero]

theorem injective_words (n : ℕ) :
    Function.Injective (fun f : Bits n => wordPoly ℤ n (signs f)) := by
  intro f g h
  apply signs_eq
  intro i hi
  have he := congrArg (fun P : ℤ[X] => P.coeff i) h
  simpa only [word_coeff _ hi] using he

theorem first_guard (hm : Decreasing m) (hs : ∃ U, Supported m U) (hr : 1 ≤ rankB m)
    (hl : 18 * firstD m ^ 7 ≤ n) (hd : delta m n (firstD m) ≤ 1) :
    Guard m n (firstD m) :=
  ⟨(firstD_spec hs hr).1,hm,hr,hl,hd⟩

/-- Paper XII, Part A, Lemma 1. The cardinalities use one Boolean
per actual sign, including at the center when n is odd. The sign of an
imposed reflection is independent of multiplicity at order one. -/
theorem finite_reconstruction (m : ℕ → ℕ) (n : ℕ)
    (hm : ∀ s t : ℕ, 0 < t → s ∣ t → m t ≤ m s)
    (hs : ∃ U, ∀ t, U < t → m t = 0)
    (hr : 1 ≤ (base m).natDegree)
    (hl : 18 * firstD m ^ 7 ≤ n) (hd : delta m n (firstD m) ≤ 1)
    (a : ℕ → ℤ) (w : ℕ → ℝ)
    (ho : ∀ i < n, Odd (a i))
    (hw : ∀ i < n, |w i| ≤ 1 - delta m n (firstD m))
    (he : wordPoly ℝ n w %ₘ (base m).map toReal =
      ((wordPoly ℤ n a) %ₘ base m).map toReal) :
    Real.exp (n * delta m n (firstD m) / 8) ≤ ((allWords (base m) n a).card : ℝ) ∧
    Real.exp (n * delta m n (firstD m) / 8) ≤ ((neither (base m) n a).card : ℝ) ∧
    (Even n → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      (∀ j < n, a (n-1-j) = σ * a j) →
      (∀ j < n, w (n-1-j) = (σ:ℝ) * w j) →
      Real.exp (n * delta m n (firstD m) / 8) ≤ ((fixed (base m) n a σ).card : ℝ)) := by
  have h := first_guard hm hs hr hl hd
  have hh := (agrees_iff h.monic).mpr he
  exact ⟨h.count_unrestricted ho hw hh,h.count_neither ho hw hh,
    fun hn _ hσ ha hv => h.count_fixed ho hw hh hn hσ ha hv⟩

end
end F167
