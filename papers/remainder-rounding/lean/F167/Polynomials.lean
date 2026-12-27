import F167.Result

/-! The word counts yield genuinely distinct sign representatives in the integer polynomial ring. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n : ℕ} {H P : ℤ[X]} {X₀ : ℝ}

/-- Count distinct polynomials with an exact remainder and an optional constraint. -/
def Many (n : ℕ) (P H : ℤ[X]) (X₀ : ℝ) (Q : (ℕ → ℤ) → Prop) : Prop :=
  ∃ S : Finset ℤ[X], X₀ ≤ (S.card:ℝ) ∧ ∀ F ∈ S, F.natDegree < n ∧
    (∀ i < n, F.coeff i = 1 ∨ F.coeff i = -1) ∧ F %ₘ P = H %ₘ P ∧ Q F.coeff

theorem on_sites {R : Type} [CommRing R] {W : R[X]} (h : W.natDegree < n) :
    wordPoly R n W.coeff = W := by
  ext i
  by_cases hi : i < n
  · exact word_coeff _ hi
  rw [coeff_eq_zero_of_natDegree_lt ((word_degree n W.coeff).trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < i)]

theorem word_reflects (f : Bits n) (σ : ℤ) :
    reflects n σ (wordPoly ℤ n (signs f)).coeff ↔ reflects n σ (signs f) := by
  unfold reflects
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [word_coeff _ hj,word_coeff _ (by omega : n-1-j < n)]

theorem many_image (hp : P.Monic) (hH : H.natDegree < n) {S : Finset (Bits n)}
    (hc : X₀ ≤ (S.card:ℝ)) {Q : (ℕ → ℤ) → Prop}
    (hm : ∀ f ∈ S, f ∈ allWords P n H.coeff ∧ Q (wordPoly ℤ n (signs f)).coeff) :
    Many n P H X₀ Q := by
  refine ⟨S.image (fun f => wordPoly ℤ n (signs f)),?_,?_⟩
  · rwa [card_image_of_injective S (injective_words n)]
  intro F hF
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hF
  obtain ⟨hr,hq⟩ := hm f hf
  have he := (member_iff hp).mp hr
  rw [on_sites hH] at he
  refine ⟨(word_degree n _).trans_lt (by omega),?_,he,hq⟩
  intro i hi
  rw [word_coeff _ hi]
  exact signs_signs f i hi

/-- Literal polynomial form. Distinct signs are counted by the cardinality of
a finite set of integer polynomials, with the exact common remainder. -/
theorem polynomial_reconstruction (m : ℕ → ℕ) (n : ℕ)
    (hm : ∀ s t : ℕ, 0 < t → s ∣ t → m t ≤ m s)
    (hs : ∃ U, ∀ t, U < t → m t = 0)
    (hr : 1 ≤ (base m).natDegree)
    (hl : 18 * firstD m ^ 7 ≤ n) (hd : delta m n (firstD m) ≤ 1)
    (H : ℤ[X]) (W : ℝ[X]) (hH : H.natDegree < n) (hW : W.natDegree < n)
    (ho : ∀ i < n, Odd (H.coeff i))
    (hw : ∀ i < n, |W.coeff i| ≤ 1 - delta m n (firstD m))
    (he : W %ₘ (base m).map toReal = (H %ₘ base m).map toReal) :
    Many n (base m) H (Real.exp (n * delta m n (firstD m) / 8))
      (fun f => ¬ reflects n 1 f ∧ ¬ reflects n (-1) f) ∧
    (Even n → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      reflects n σ H.coeff → reflects n (σ:ℝ) W.coeff →
      Many n (base m) H (Real.exp (n * delta m n (firstD m) / 8)) (reflects n σ)) := by
  have hp := (first_guard hm hs hr hl hd).monic
  obtain ⟨_,hu,hf⟩ := finite_reconstruction m n hm hs hr hl hd H.coeff W.coeff
    ho hw (by rwa [on_sites hH,on_sites hW])
  constructor
  · refine many_image hp hH hu ?_
    intro f h
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
    exact ⟨ha,fun h => hb ((word_reflects _ _).mp h),fun h => hc ((word_reflects _ _).mp h)⟩
  intro hn σ hσ ha hv
  refine many_image hp hH (hf hn σ hσ ha hv) ?_
  intro f h
  obtain ⟨hh,ht⟩ := mem_filter.mp h
  exact ⟨hh,(word_reflects _ _).mpr ht⟩

end
end F167
