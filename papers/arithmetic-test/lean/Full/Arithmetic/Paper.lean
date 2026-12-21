import Arithmetic.PolynomialWords
import Arithmetic.LargestRequest
import Arithmetic.Radius

/-! The two theorems with their quantifiers unfolded. Use distinct
integer polynomials, literal quotient classes and real cutoff lengths. -/
namespace Arithmetic.Paper
open Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {m n k : ℕ} {a : ℝ} {r : Bool} {g : IntegerClass m k a}

def Request (n k : ℕ) (r : Bool) : Prop :=
  ∃ P : ℤ[X], Littlewood n P ∧ k ≤ rootMultiplicity 1 P ∧ Meets r n k P.coeff

def ExactRequest (n k : ℕ) (r : Bool) : Prop :=
  ∃ P : ℤ[X], Littlewood n P ∧ rootMultiplicity 1 P = k ∧ Meets r n k P.coeff

def Count (m n k : ℕ) (r : Bool) (a : ℝ) (g : IntegerClass m k a) : Prop :=
  ∃ S : Finset ℤ[X], Real.exp ((block m:ℝ)^eps m) < (S.card:ℝ) ∧
    ∀ P ∈ S, Littlewood n P ∧ rootMultiplicity 1 P = k ∧
      P.map toReal %ₘ (orderPoly m k * listPoly (retained m k a)).map toReal =
        realData (orderPoly m k) g ∧
      (r = true → Mirror n k P.coeff) ∧
      (r = false → ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ¬ Reflection n σ P.coeff)

theorem counted (hn : 0 < n) (h : ClassCount m n k r a g) : Count m n k r a g := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨S.map ⟨encode,encode_injective⟩,by rwa [card_map],?_⟩
  intro P hP
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hP
  change Littlewood n (encode f) ∧ _
  obtain ⟨ho,hd,hr,hu⟩ := he f hf
  refine ⟨encode_littlewood hn f,(multiplicity_eq_iff hn (signs_signs f)).mpr ho,?_,?_,?_⟩
  · simpa only [Function.Embedding.coeFn_mk,encode,word_map,Int.coe_castRingHom] using hd
  · simpa only [Function.Embedding.coeFn_mk,encode_coeff] using hr
  · simpa only [Function.Embedding.coeFn_mk,encode_coeff] using hu

theorem one :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ n : ℕ, block m ≤ n → n < 2*block m →
      ∀ k : ℕ, 0 < k → ∀ r : Bool, ∀ a : ℝ, eps m ≤ a → a ≤ 7/8 →
        (Request n k r → ∃ g, Accepts m n k r a 1 g) ∧
        ((∃ g, Accepts m n k r a (1-margin m a) g) → ExactRequest n k r) ∧
        (∀ g, Accepts m n k r a (1-margin m a) g → Count m n k r a g) := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 quotient_one
  refine ⟨max 2 m₀,le_max_left _ _,?_⟩
  intro m hm n h₁ h₂ k hk r a ha hb
  have hn : InBlock m n := ⟨h₁,h₂⟩
  obtain ⟨ho,hi,hc⟩ := hm₀ m (le_trans (le_max_right _ _) hm) n k r hn hk a ⟨ha,hb⟩
  exact ⟨fun h => ho ((atLeast_polynomial hn.pos).mpr h),
    fun h => (exact_polynomial hn.pos).mp (hi h),fun g h => counted hn.pos (hc g h)⟩

def Gap (m n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ r : Bool,
    (∃ g, Accepts m n k r (eps m) 1 g) ∧
    ¬ ∃ g, Accepts m n k r (eps m) (1-margin m (eps m)) g

theorem gap_iff (hm : 2 ≤ m) (hn : InBlock m n) : Gap m n ↔ Disagrees m n := by
  simp only [Gap,Disagrees,Outer,Inner,box_classes hm hn]

def exceptional (m : ℕ) : Finset ℕ :=
  (Ico (block m) (2*block m)).filter (Gap m)

def cumulative (Y : ℝ) : Finset ℕ :=
  (Icc 4 ⌊Y⌋₊).filter (fun n => Gap (ell n) n)

theorem exceptional_eq (hm : 2 ≤ m) : exceptional m = exceptions m := by
  ext n
  rw [exceptional,mem_filter,mem_Ico,mem_exceptions]
  exact and_congr_right (fun h => gap_iff hm h)

theorem cumulative_eq (Y : ℝ) : cumulative Y = through ⌊Y⌋₊ := by
  ext n
  rw [cumulative,through,mem_filter,mem_filter,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨hl,hu⟩,hg⟩
    have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hl
    have hn := block_log (show 0 < n by omega)
    exact ⟨by omega,ell n,hm,mem_exceptions.mpr ⟨hn,(gap_iff hm hn).mp hg⟩⟩
  · rintro ⟨hu,m,hm,he⟩
    obtain ⟨hn,hg⟩ := mem_exceptions.mp he
    have hl := (block_mono hm).trans hn.1
    rw [hn.log_eq]
    exact ⟨⟨hl,by omega⟩,(gap_iff hm hn).mpr hg⟩

theorem two (η : ℝ) (hη : 0 < η) :
    (∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
       ((exceptional m).card:ℝ) ≤ (block m:ℝ)^(1/8+η)) ∧
    (∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
       ((cumulative Y).card:ℝ) ≤ Y^(1/8+η) ∧
       ((holesThrough ⌊Y⌋₊).card:ℝ) ≤ Y^(1/8+η)) := by
  obtain ⟨hb,ht,hh,_⟩ := ContinuousTime.manuscript_two
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (hb η hη)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 ((ht η hη).and (hh η hη))
  refine ⟨⟨max 2 m₀,le_max_left _ _,?_⟩,⟨max 4 Y₀,le_max_left _ _,?_⟩⟩
  · intro m hm
    rw [exceptional_eq (le_trans (le_max_left _ _) hm)]
    exact hm₀ m (le_trans (le_max_right _ _) hm)
  · intro Y hY
    rw [cumulative_eq]
    exact hY₀ Y (le_trans (le_max_right _ _) hY)

theorem finite_obstruction (hm : 2 ≤ m) (hn : InBlock m n) (hk : 0 < k) (hc : k ≤ cap m)
    (h : ¬∃ g, Accepts m n k r a 1 g) : ¬Request n k r := by
  intro hr
  exact h ((box_classes hm hn).mp (finite_necessity (by omega) hn hk hc
    ((atLeast_polynomial hn.pos).mpr hr) a))

theorem above_cap {c : ℝ} (hk : cap m < k) : ¬∃ g, Accepts m n k r a c g := by
  rintro ⟨_,_,h,_⟩
  exact (not_le_of_gt hk) h

theorem inner_implies_outer (hm : 2 ≤ m) (hn : InBlock m n) (k : ℕ) (r : Bool) :
    (∃ g, Accepts m n k r (eps m) (1-margin m (eps m)) g) →
      ∃ g, Accepts m n k r (eps m) 1 g :=
  fun h => (box_classes hm hn).mp (inner_outer ((box_classes hm hn).mpr h))

def DecidesAll (m n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ r : Bool,
    (Request n k r ↔ ∃ g, Accepts m n k r (eps m) 1 g) ∧
    ((∃ g, Accepts m n k r (eps m) 1 g) ↔
      ∃ g, Accepts m n k r (eps m) (1-margin m (eps m)) g) ∧
    ((∃ g, Accepts m n k r (eps m) (1-margin m (eps m)) g) ↔ ExactRequest n k r)

theorem decides_iff (hm : 2 ≤ m) (hn : InBlock m n) : DecidesAll m n ↔ Decides m n := by
  simp only [DecidesAll,Request,ExactRequest,Decides,Outer,Inner,box_classes hm hn,
    atLeast_polynomial hn.pos,exact_polynomial hn.pos]

theorem outside :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, ¬Gap (ell n) n →
      DecidesAll (ell n) n ∧
      (∃ h : ℕ, IsGreatest {k | Request n k false} h ∧
        {k | 0 < k ∧ ExactRequest n k false} = Set.Icc 1 h) ∧
      ∀ k : ℕ, 0 < k → Request n k true → ExactRequest n k true := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 ContinuousTime.manuscript_two.2.2.2
  refine ⟨max 4 (block m₀),le_max_left _ _,?_⟩
  intro n hn he
  obtain ⟨hl,hu⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by omega
  have hb := block_log hn'
  have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hl
  have hc : m₀ ≤ ell n := Nat.le_log_of_pow_le (by decide) hu
  have hd := hm₀ _ hc _ hb (fun h => he ((gap_iff hm hb).mpr (mem_exceptions.mp h).2))
  obtain ⟨h,hh⟩ := max_order_exists hn'
  refine ⟨(decides_iff hm hb).mpr hd,⟨h,?_,?_⟩,?_⟩
  · simpa only [atLeast_polynomial hn',Request] using hh
  · simpa only [exact_polynomial hn',ExactRequest] using hd.free_spectrum hh
  · intro j hj hp
    exact (exact_polynomial hn').mp ((hd.atLeast_exact hj).mp ((atLeast_polynomial hn').mpr hp))

theorem maximum_exact (hn : 0 < n) :
    ∃ h : ℕ, IsGreatest {k | Request n k false} h ∧
      IsGreatest {k | ExactRequest n k false} h := by
  obtain ⟨h,hh⟩ := max_order_exists hn
  have ht : IsGreatest {k | Request n k false} h := by
    simpa only [atLeast_polynomial hn,Request] using hh
  obtain ⟨P,hP,hk,hr⟩ := ht.1
  have hs : rootMultiplicity 1 P ≤ h := ht.2 (show Request n (rootMultiplicity 1 P) false from
    ⟨P,hP,le_rfl,fun _ => by contradiction⟩)
  refine ⟨h,ht,⟨P,hP,le_antisymm hs hk,hr⟩,?_⟩
  rintro j ⟨Q,hQ,hj,hq⟩
  exact ht.2 (show Request n j false from ⟨Q,hQ,hj.ge,hq⟩)

def Hole (n : ℕ) : Prop :=
  ∃ h k : ℕ, IsGreatest {i | ExactRequest n i false} h ∧
    0 < k ∧ k < h ∧ ¬ ExactRequest n k false

theorem hole_iff (hn : 0 < n) : Hole n ↔ hole n := by
  obtain ⟨h,hh,ht⟩ := maximum_exact hn
  constructor
  · rintro ⟨g,j,hg,hj,hg',he⟩
    exact ⟨h,j,hj,hg'.le.trans (ht.2 hg.1),(atLeast_polynomial hn).mpr hh.1,
      fun hc => he ((exact_polynomial hn).mp hc)⟩
  · rintro ⟨g,j,hj,hg',hg,he⟩
    have hu := hg'.trans (hh.2 ((atLeast_polynomial hn).mp hg))
    have hc : ¬ExactRequest n j false := fun t => he ((exact_polynomial hn).mpr t)
    exact ⟨h,j,ht,hj,lt_of_le_of_ne hu (by rintro rfl; exact hc ht.1),hc⟩

theorem hole_count (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y ≥ Y₀,
      (((Icc 1 ⌊Y⌋₊).filter Hole).card:ℝ) ≤ Y^(1/8+η) := by
  obtain ⟨Y₀,hy,hY⟩ := (two η hη).2
  refine ⟨Y₀,hy,?_⟩
  intro Y h
  have he : (Icc 1 ⌊Y⌋₊).filter Hole = holesThrough ⌊Y⌋₊ :=
    filter_congr fun _ hi => hole_iff (mem_Icc.mp hi).1
  rw [he]
  exact (hY _ h).2

end
end Arithmetic.Paper
