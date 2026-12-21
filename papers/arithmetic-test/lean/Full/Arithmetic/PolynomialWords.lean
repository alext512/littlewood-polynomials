import Arithmetic.QuotientBox

/-! Equivalent formulations using actual integer polynomials and the
multiplicity of one. No identification under negation or reflection. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {n k : ℕ} {u : Obstruction.Word} {P : ℤ[X]} {r : Bool}

def Littlewood (n : ℕ) (P : ℤ[X]) : Prop :=
  P.natDegree + 1 = n ∧ ∀ j < n, P.coeff j = 1 ∨ P.coeff j = -1

def encode {n : ℕ} (f : Bits n) : ℤ[X] := wordPoly ℤ n (signs f)

theorem encode_coeff (f : Bits n) : (encode f).coeff = signs f := by
  funext j
  by_cases hj : j < n
  · exact word_coeff _ hj
  rw [signs,dif_neg hj]
  by_cases hn : n = 0
  · subst n
    simp [encode,wordPoly]
  exact coeff_eq_zero_of_natDegree_lt ((word_degree n _).trans_lt (by omega))

theorem encode_injective : Function.Injective (encode (n:=n)) := by
  intro f g h
  apply signs_eq
  intro j _
  rw [← encode_coeff f,← encode_coeff g,h]

theorem encode_littlewood (hn : 0 < n) (f : Bits n) : Littlewood n (encode f) := by
  have hd : (encode f).natDegree = n-1 := (signs_degree hn (signs_signs f)).2
  exact ⟨by omega,by rw [encode_coeff]; exact signs_signs f⟩

theorem Littlewood.unique (h : Littlewood n P) : ∃! f : Bits n, encode f = P := by
  obtain ⟨hd,hv⟩ := h
  obtain ⟨f,hf⟩ := of_signs hv
  have he : encode f = P := by
    refine Eq.trans ?_ (word_of_coeff (n:=n) (P:=P) (by omega) (by omega))
    unfold encode wordPoly
    apply sum_congr rfl
    intro j hj
    rw [hf j (mem_range.mp hj)]
  exact ⟨f,he,fun g hg => encode_injective (hg.trans he.symm)⟩

theorem all_littlewood (hn : 0 < n) :
    (Set.range (encode (n:=n))) = {P | Littlewood n P} := by
  ext P
  exact ⟨by rintro ⟨f,rfl⟩; exact encode_littlewood hn f,
    fun h => (Littlewood.unique h).exists⟩

def allWords (n : ℕ) : Finset ℤ[X] :=
  univ.map ⟨encode (n:=n),encode_injective⟩

theorem mem_allWords (hn : 0 < n) :
    P ∈ allWords n ↔ Littlewood n P := by
  rw [← show P ∈ {Q | Littlewood n Q} ↔ Littlewood n P from Iff.rfl,
    ← all_littlewood hn]
  simp [allWords,Set.mem_range]

theorem count_littlewood (n : ℕ) : (allWords n).card = 2^n := by
  simp [allWords,Bits,Fintype.card_fun]

theorem multiplicity_iff (hn : 0 < n) (hu : Obstruction.Signs n u) :
    k ≤ rootMultiplicity 1 (Obstruction.polynomial n u) ↔ Obstruction.Order n u k := by
  rw [le_rootMultiplicity_iff (signs_degree hn hu).1,_root_.map_one,Symmetry.divisibility]

theorem multiplicity_eq_iff (hn : 0 < n) (hu : Obstruction.Signs n u) :
    rootMultiplicity 1 (Obstruction.polynomial n u) = k ↔ Obstruction.Exact n u k := by
  have h := multiplicity_iff (k:=k) hn hu
  have h' := multiplicity_iff (k:=k+1) hn hu
  constructor
  · intro he
    have ho := h.mp he.ge
    refine ⟨ho,fun hz => ?_⟩
    have hu' : Obstruction.Order n u (k+1) := by
      intro t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hl|rfl
      · exact ho _ hl
      · exact hz
    have := h'.mpr hu'
    omega
  · rintro ⟨ho,ht⟩
    exact le_antisymm (Nat.le_of_not_gt fun he => ht (h'.mp he k (by omega))) (h.mpr ho)

theorem atLeast_polynomial (hn : 0 < n) :
    AtLeast n k r ↔
      ∃ P : ℤ[X], Littlewood n P ∧ k ≤ rootMultiplicity 1 P ∧ Meets r n k P.coeff := by
  constructor
  · rintro ⟨f,hf,hr⟩
    exact ⟨encode f,encode_littlewood hn f,(multiplicity_iff hn (signs_signs f)).mpr hf,
      by rwa [encode_coeff]⟩
  · rintro ⟨P,hP,hk,hr⟩
    obtain ⟨f,rfl⟩ := hP.unique.exists
    exact ⟨f,(multiplicity_iff hn (signs_signs f)).mp hk,by rwa [encode_coeff] at hr⟩

theorem exact_polynomial (hn : 0 < n) :
    Exact n k r ↔
      ∃ P : ℤ[X], Littlewood n P ∧ rootMultiplicity 1 P = k ∧ Meets r n k P.coeff := by
  constructor
  · rintro ⟨f,hf,hr⟩
    exact ⟨encode f,encode_littlewood hn f,(multiplicity_eq_iff hn (signs_signs f)).mpr hf,
      by rwa [encode_coeff]⟩
  · rintro ⟨P,hP,hk,hr⟩
    obtain ⟨f,rfl⟩ := hP.unique.exists
    exact ⟨f,(multiplicity_eq_iff hn (signs_signs f)).mp hk,by rwa [encode_coeff] at hr⟩

def plusSites (n : ℕ) (u : Obstruction.Word) := (range n).filter fun j => u j = 1

def minusSites (n : ℕ) (u : Obstruction.Word) := (range n).filter fun j => u j = -1

theorem site_partition (hu : Obstruction.Signs n u) :
    Disjoint (plusSites n u) (minusSites n u) ∧ plusSites n u ∪ minusSites n u = range n := by
  constructor
  · rw [disjoint_left]
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  · ext i
    simp only [plusSites,minusSites,mem_union,mem_filter,mem_range]
    exact ⟨fun h => h.elim And.left And.left,fun h => or_iff_not_imp_left.mpr
      fun ha => ⟨h,(hu i h).resolve_left (fun hh => ha ⟨h,hh⟩)⟩⟩

theorem signed_moment (hu : Obstruction.Signs n u) (t : ℕ) :
    Obstruction.moment n u t =
      (∑ j ∈ plusSites n u, (j:ℤ)^t) - ∑ j ∈ minusSites n u, (j:ℤ)^t := by
  rw [Obstruction.moment,plusSites,minusSites,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rcases hu j (mem_range.mp hj) with h|h <;> simp [h]

theorem same_size (hu : Obstruction.Signs n u) :
    Obstruction.moment n u 0 = 0 ↔ (plusSites n u).card = (minusSites n u).card := by
  rw [signed_moment hu,sub_eq_zero]
  simp

theorem same_sums (hn : 0 < n) (hu : Obstruction.Signs n u) :
    k ≤ rootMultiplicity 1 (Obstruction.polynomial n u) ↔
      ∀ t < k, (∑ j ∈ plusSites n u, (j:ℤ)^t) = ∑ j ∈ minusSites n u, (j:ℤ)^t := by
  simp only [multiplicity_iff hn hu,Obstruction.Order,signed_moment hu,sub_eq_zero]

theorem root_cast {R : Type} [CommRing R] [CharZero R] [IsDomain R] (P : ℤ[X]) :
    rootMultiplicity 1 (P.map (Int.castRingHom R)) = rootMultiplicity 1 P := by
  by_cases hp : P = 0
  · simp [hp]
  let f := Int.castRingHom R
  have hf : Function.Injective f := Int.cast_injective
  have hg : P.map f ≠ 0 := by
    intro he
    exact hp (Polynomial.map_injective f hf (he.trans (Polynomial.map_zero f).symm))
  have h (k : ℕ) : k ≤ rootMultiplicity 1 (P.map f) ↔ k ≤ rootMultiplicity 1 P := by
    rw [le_rootMultiplicity_iff hg,le_rootMultiplicity_iff hp,
      ← Polynomial.map_dvd_map f hf ((monic_X_sub_C 1).pow k)]
    simp
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

end
end Arithmetic
