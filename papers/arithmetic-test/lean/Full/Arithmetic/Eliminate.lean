import Arithmetic.Enumeration

/-! Fourier–Motzkin elimination on finite rational inequalities.
The same finite projection works over any linearly ordered field. -/
namespace Arithmetic.LP
open Finset

structure Row (n : ℕ) where
  constant : ℚ
  coeff : Fin n → ℚ
  deriving DecidableEq

variable {n : ℕ}

def Row.tail (q : Row (n+1)) : Row n := ⟨q.constant,fun j => q.coeff j.succ⟩
def Row.pivot (q : Row (n+1)) : ℚ := q.coeff 0
def Row.endPoint (q : Row (n+1)) : Row n :=
  ⟨-q.constant / q.pivot,fun j => -q.coeff j.succ / q.pivot⟩
def Row.diff (q r : Row n) : Row n := ⟨q.constant-r.constant,fun i => q.coeff i - r.coeff i⟩

def lowers (s : Finset (Row (n+1))) := s.filter fun q => q.pivot < 0
def uppers (s : Finset (Row (n+1))) := s.filter fun q => 0 < q.pivot

def eliminate (s : Finset (Row (n+1))) : Finset (Row n) :=
  ((s.filter fun q => q.pivot = 0).image Row.tail) ∪
  ((lowers s ×ˢ uppers s).image fun t => t.1.endPoint.diff t.2.endPoint)

def check : {n : ℕ} → Finset (Row n) → Bool
  | 0, s => decide (∀ q ∈ s, q.constant ≤ 0)
  | _+1, s => check (eliminate s)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Row.value (q : Row n) (x : Fin n → K) : K :=
  q.constant + ∑ j, (q.coeff j:K)*x j

def Holds (s : Finset (Row n)) (x : Fin n → K) : Prop :=
  ∀ q ∈ s, q.value x ≤ 0

def Solvable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset (Row n)) : Prop := ∃ x : Fin n → K, Holds s x

variable {s : Finset (Row (n+1))} {q r : Row (n+1)} {x : Fin n → K} {y : K}

theorem Row.diff_value (q r : Row n) (x : Fin n → K) :
    (q.diff r).value x = q.value x - r.value x := by
  simp only [diff,value,Rat.cast_sub,sub_mul,sum_sub_distrib]
  ring

theorem Row.endPoint_value (q : Row (n+1)) (x : Fin n → K) :
    q.endPoint.value x = -q.tail.value x / q.pivot := by
  simp only [endPoint,tail,value,Rat.cast_div,Rat.cast_neg,div_mul_eq_mul_div,
    neg_mul,← Finset.sum_div,sum_neg_distrib,← add_div,neg_add]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Row.cons_value (q : Row (n+1)) (y : K) (x : Fin n → K) :
    q.value (Fin.cons y x) = q.tail.value x + q.pivot*y := by
  simp only [value,tail,pivot,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

omit [IsStrictOrderedRing K] in
theorem Row.le_zero (hq : q.pivot = 0) :
    q.value (Fin.cons y x) ≤ 0 ↔ q.tail.value x ≤ 0 := by
  rw [cons_value,hq,Rat.cast_zero,zero_mul,add_zero]

theorem Row.lower (hq : q.pivot < 0) :
    q.value (Fin.cons y x) ≤ 0 ↔ q.endPoint.value x ≤ y := by
  rw [cons_value,endPoint_value,div_le_iff_of_neg (by exact_mod_cast hq)]
  constructor <;> intro h <;> linarith

theorem Row.upper (hq : 0 < q.pivot) :
    q.value (Fin.cons y x) ≤ 0 ↔ y ≤ q.endPoint.value x := by
  rw [cons_value,endPoint_value,le_div_iff₀ (by exact_mod_cast hq)]
  constructor <;> intro h <;> linarith

theorem project_iff :
    Holds (eliminate s) x ↔
      (∀ q ∈ s, q.pivot = 0 → q.tail.value x ≤ 0) ∧
      (∀ q ∈ lowers s, ∀ r ∈ uppers s, q.endPoint.value x ≤ r.endPoint.value x) := by
  constructor
  · intro h
    refine ⟨fun q hq h0 => h _ (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨hq,h0⟩))),?_⟩
    intro q hq r hr
    have hh := h _ (mem_union_right _ (mem_image.mpr ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,rfl⟩))
    rwa [Row.diff_value,sub_nonpos] at hh
  · rintro ⟨h0,hp⟩ q hq
    rcases mem_union.mp hq with hl|hr
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
      exact h0 _ (mem_filter.mp hr).1 (mem_filter.mp hr).2
    · obtain ⟨⟨r,t⟩,hh,rfl⟩ := mem_image.mp hr
      rw [Row.diff_value,sub_nonpos]
      exact hp r (mem_product.mp hh).1 t (mem_product.mp hh).2

omit [IsStrictOrderedRing K] in
theorem choose_between (s t : Finset (Row (n+1))) (x : Fin n → K)
    (h : ∀ q ∈ s, ∀ r ∈ t, q.endPoint.value x ≤ r.endPoint.value x) :
    ∃ y : K, (∀ q ∈ s, q.endPoint.value x ≤ y) ∧ (∀ r ∈ t, y ≤ r.endPoint.value x) := by
  by_cases hs : s.Nonempty
  · obtain ⟨q,hq,he⟩ := exists_max_image s (fun q => q.endPoint.value x) hs
    exact ⟨_,he,h q hq⟩
  by_cases ht : t.Nonempty
  · obtain ⟨r,hr,he⟩ := exists_min_image t (fun r => r.endPoint.value x) ht
    exact ⟨_,fun q hq => h q hq r hr,he⟩
  exact ⟨0,fun q hq => (hs ⟨q,hq⟩).elim,fun r hr => (ht ⟨r,hr⟩).elim⟩

theorem eliminate_iff : Holds (eliminate s) x ↔ ∃ y : K, Holds s (Fin.cons y x) := by
  rw [project_iff]
  constructor
  · rintro ⟨h0,hp⟩
    obtain ⟨y,hl,hu⟩ := choose_between _ _ _ hp
    refine ⟨y,?_⟩
    intro q hq
    rcases lt_trichotomy q.pivot 0 with hn|hz|hpos
    · exact (Row.lower hn).mpr (hl q (mem_filter.mpr ⟨hq,hn⟩))
    · exact (Row.le_zero hz).mpr (h0 q hq hz)
    · exact (Row.upper hpos).mpr (hu q (mem_filter.mpr ⟨hq,hpos⟩))
  · rintro ⟨y,hy⟩
    refine ⟨fun q hq hz => (Row.le_zero hz).mp (hy q hq),?_⟩
    intro q hq r hr
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    obtain ⟨hr,hu⟩ := mem_filter.mp hr
    exact ((Row.lower hl).mp (hy q hq)).trans ((Row.upper hu).mp (hy r hr))

theorem check_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ {n : ℕ} (s : Finset (Row n)), check s = true ↔ Solvable K s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [check,decide_eq_true_iff]
    constructor
    · intro h
      refine ⟨Fin.elim0,fun q hq => ?_⟩
      simp only [Row.value,Finset.univ_eq_empty,sum_empty,add_zero]
      exact_mod_cast h q hq
    · rintro ⟨x,hx⟩ q hq
      have hh := hx q hq
      simp only [Row.value,Finset.univ_eq_empty,sum_empty,add_zero] at hh
      exact_mod_cast hh
  | succ n ih =>
    intro s
    rw [check,ih]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := eliminate_iff.mp hx
      exact ⟨_,hy⟩
    · rintro ⟨x,hx⟩
      refine ⟨Fin.tail x,eliminate_iff.mpr ⟨x 0,?_⟩⟩
      simpa only [Fin.cons_self_tail] using hx

theorem rational_iff_real (s : Finset (Row n)) : Solvable ℚ s ↔ Solvable ℝ s :=
  (check_iff ℚ s).symm.trans (check_iff ℝ s)

end Arithmetic.LP
