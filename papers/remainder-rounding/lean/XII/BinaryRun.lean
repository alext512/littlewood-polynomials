import XII.Elimination

/-! Exact elimination decision and a one-bit encoding of every field entry in every stage. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k : ℕ}

def reduce (R : Rows d) : ℕ → Rows d
  | 0 => R
  | j+1 => if h : j < d then step (reduce R j) ⟨j,h⟩ else reduce R j

theorem reduce_iff (R : Rows d) (a : ℕ) : Possible (reduce R a) ↔ Possible R := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [reduce]
    split
    · exact (step_iff _ _).trans ih
    exact ih

theorem reduce_zero (R : Rows d) (a : ℕ) :
    ∀ j : Fin d, j.val < a → ∀ i, (reduce R a).entry i j = 0 := by
  induction a with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ a ih =>
    intro j hj i
    rw [reduce]
    split_ifs with h
    · by_cases he : j.val = a
      · rw [show j = ⟨a,h⟩ from Fin.ext he]
        exact step_zero _ _ _
      exact step_preserves (ih j (by omega)) _ _
    exact ih j (by omega) i

def accept (R : Rows d) : Bool := decide (∀ i, (reduce R d).rhs i = 0)

theorem accept_iff (R : Rows d) : accept R = true ↔ Possible R := by
  have he (u : Fin d → ZMod 2) (i : Fin d) : value (reduce R d) i u = 0 := by
    exact sum_eq_zero fun j _ => by rw [reduce_zero R d j j.isLt,zero_mul]
  rw [accept,decide_eq_true_eq,← reduce_iff R d]
  constructor
  · intro h
    exact ⟨0,fun i => (he _ i).trans (h i).symm⟩
  rintro ⟨u,hu⟩ i
  exact (hu i).symm.trans (he u i)

/-- Flatten the d×d binary matrix and the d binary right-hand sides. -/
def store (R : Rows d) (i : Fin d) (j : Fin (d+1)) : Bool :=
  if h : j.val < d then decide (R.entry i ⟨j,h⟩ = 1) else decide (R.rhs i = 1)

theorem bit_eq {u v : ZMod 2} (he : decide (u = 1) = decide (v = 1)) : u = v := by
  rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl <;> first | rfl | simp at he

theorem store_injective : Function.Injective (store (d:=d)) := by
  rintro ⟨A,b⟩ ⟨B,c⟩ h
  have he : A = B := by
    funext i j
    have hu := congrFun (congrFun h i) (Fin.castSucc j)
    simp only [store,Fin.coe_castSucc,dif_pos j.isLt,Fin.eta] at hu
    exact bit_eq hu
  have hb : b = c := by
    funext i
    have hu := congrFun (congrFun h i) (Fin.last d)
    simp only [store,Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true] at hu
    exact bit_eq hu
  rw [he,hb]

/-- Even retaining all d+1 successive matrices uses at most (d+1)³ bits. -/
def eliminationBits (d : ℕ) := (d+1)*d*(d+1)

theorem elimination_space (h : Range n k) :
    eliminationBits (modulus n k).natDegree ≤ (16*k^2+1)^3 := by
  have hd := h.degree
  rw [eliminationBits,pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

end
end XII.Binary
