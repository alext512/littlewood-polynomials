import XII.Quadrature
import Arithmetic.InverseNorm

/-! The actual complex root rows for any of the lists and their common estimates. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

abbrev Node := ℂ × ℕ
abbrev Box (S : Finset Node) := ↥S
def rows (D : ℕ) (m : ℕ → ℕ) : Finset Node :=
  (Icc 1 D).biUnion fun d => primitiveRoots d ℂ ×ˢ range (m d)

def belongs (m : ℕ → ℕ) (D : ℕ) (u : Node) (d : ℕ) :=
  d ∈ Icc 1 D ∧ IsPrimitiveRoot u.1 d ∧ u.2 < m d

variable {m : ℕ → ℕ} {S : Finset Node} {D n t d : ℕ} {u : Node} {V : ℝ}

theorem rows_mem : u ∈ rows D m ↔ ∃ d, belongs m D u d := by
  simp only [rows,mem_biUnion,mem_product,mem_range,belongs]
  exact exists_congr fun d => and_congr_right fun hd =>
    and_congr_left' (mem_primitiveRoots (mem_Icc.mp hd).1)

theorem rows_card (hm : ∀ d ∈ Icc 1 D, m d ≤ D) : (rows D m).card ≤ D^3 := by
  refine card_biUnion_le.trans ?_
  have h (d : ℕ) (hd : d ∈ Icc 1 D) :
      (primitiveRoots d ℂ ×ˢ range (m d)).card ≤ D * D := by
    rw [card_product,Complex.card_primitiveRoots,card_range]
    exact Nat.mul_le_mul ((Nat.totient_le d).trans (mem_Icc.mp hd).2) (hm d hd)
  refine (sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [Nat.card_Icc,add_tsub_cancel_right,smul_eq_mul,pow_succ',sq]

structure Bounded (S : Finset Node) (D : ℕ) : Prop where
  cards : S.card ≤ D^3
  positive : 0 < D
  find : ∀ u ∈ S, ∃ d ∈ Icc 1 D, IsPrimitiveRoot u.1 d
  degree : ∀ u ∈ S, u.2 ≤ D

theorem rows_bounded (hd : 0 < D) (hm : ∀ d ∈ Icc 1 D, m d ≤ D) :
    Bounded (rows D m) D := by
  refine ⟨rows_card hm,hd,?_,?_⟩
  · intro u hu
    obtain ⟨d,h,hz,_⟩ := rows_mem.mp hu
    exact ⟨d,h,hz⟩
  intro u hu
  obtain ⟨d,h,_,he⟩ := rows_mem.mp hu
  exact he.le.trans (hm d h)

theorem Bounded.modulus (h : Bounded S D) (u : Box S) : ‖u.val.1‖ = 1 := by
  obtain ⟨d,hd,hz⟩ := h.find _ u.property
  exact primitive_norm (mem_Icc.mp hd).1 hz

theorem Bounded.card_le (h : Bounded S D) : (Fintype.card (Box S):ℝ) ≤ (D:ℝ)^3 := by
  rw [Fintype.card_coe]
  exact_mod_cast h.cards

theorem Bounded.wave_le (h : Bounded S D) (u : Box S) (ht : t < n) :
    ‖wave n 0 u.val.1 u.val.2 t‖ ≤ bound D := by
  rw [wave,norm_mul,norm_pow,h.modulus,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact column_sup (h.degree _ u.property) (point_mem (by omega) (by omega))

def error (n D : ℕ) := quadError n (D^3) D D

theorem error_nonneg (n D : ℕ) : 0 ≤ error n D := by unfold error quadError quadBound; positivity

theorem error_mono (ht : t ≤ D^3) (hv : V ≤ D) (n : ℕ) : quadError n t D V ≤ error n D := by
  calc
    _ ≤ quadError n t D D := by unfold quadError quadBound; gcongr
    _ ≤ _ := by unfold error quadError quadBound; gcongr

end
end XII.Frame
