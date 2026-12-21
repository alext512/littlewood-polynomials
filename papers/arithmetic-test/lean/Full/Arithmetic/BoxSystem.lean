import Arithmetic.Eliminate

/-! Encoding of a bounded real or rational system. Each equality row
is represented by its two directed inequalities. -/
namespace Arithmetic.LP
open Finset

variable {n d : ℕ}

def Row.negate (q : Row n) : Row n := ⟨-q.constant,fun i => -q.coeff i⟩
def site (j : Fin n) (c : ℚ) (σ : ℚ) : Row n :=
  ⟨-c,fun i => if i = j then σ else 0⟩
def equation (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (i : Fin d) : Row n :=
  ⟨-(b i:ℚ),fun j => A j i⟩

def system (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (c : ℚ) : Finset (Row n) :=
  (univ.image fun j => site j c 1) ∪ (univ.image fun j => site j c (-1)) ∪
  (univ.image (equation A b)) ∪ (univ.image fun i => (equation A b i).negate)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def realizes (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (c : ℚ) (x : Fin n → K) :=
  (∀ j, |x j| ≤ (c:K)) ∧ ∀ i, ∑ j, x j*(A j i:K) = (b i:K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem site_value (j : Fin n) (c σ : ℚ) (x : Fin n → K) :
    (site j c σ).value x = -(c:K) + (σ:K)*x j := by
  simp [site,Row.value,apply_ite Rat.cast,ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem equation_value (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (i : Fin d)
    (x : Fin n → K) :
    (equation A b i).value x = -(b i:K) + ∑ j, x j * (A j i:K) := by
  simp only [equation,Row.value,Rat.cast_neg,Rat.cast_intCast,mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem negate_value (q : Row n) (x : Fin n → K) : q.negate.value x = -q.value x := by
  simp [Row.negate,Row.value,neg_add,add_comm]

theorem system_iff (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (c : ℚ) (x : Fin n → K) :
    Holds (system A b c) x ↔ realizes A b c x := by
  simp only [Holds,system,forall_mem_union,forall_mem_image,mem_univ,true_implies,site_value,
    negate_value,equation_value,Rat.cast_neg,Rat.cast_one,one_mul,neg_mul]
  constructor
  · rintro ⟨⟨⟨hu,hl⟩,he⟩,hf⟩
    exact ⟨fun j => abs_le.mpr ⟨by linarith [@hl j],by linarith [@hu j]⟩,
      fun i => by linarith [@he i,@hf i]⟩
  · rintro ⟨hb,he⟩
    refine ⟨⟨⟨fun j => ?_,fun j => ?_⟩,fun i => ?_⟩,fun i => ?_⟩
    · linarith [(abs_le.mp (hb j)).2]
    · linarith [(abs_le.mp (hb j)).1]
    · rw [he i]; simp
    · rw [he i]; simp

theorem certificate (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (c : ℚ) :
    (∃ x : Fin n → ℝ, realizes A b c x) ↔ ∃ x : Fin n → ℚ, realizes A b c x := by
  simp only [← system_iff]
  exact (rational_iff_real _).symm

end Arithmetic.LP
