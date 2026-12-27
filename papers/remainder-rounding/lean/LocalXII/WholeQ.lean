import LocalXII.Book
import LocalXII.ColumnsD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

/-- A common positive denominator will be supplied separately. -/
def Whole (q : ℕ) (x : ℝ) : Prop := ∃ i : ℤ, (i:ℝ) = q*x
def Scales (q : ℕ) (A : ℝ[X]) : Prop := ∀ i, Whole q (A.coeff i)

theorem integer (q : ℕ) (i : ℤ) : Whole q (i:ℝ) :=
  ⟨q*i,by push_cast; rfl⟩

theorem whole_zero (q : ℕ) : Whole q 0 := by simpa using integer q 0

theorem Whole.add (h : Whole u x) (g : Whole u y) : Whole u (x+y) := by
  obtain ⟨i,p⟩ := h
  obtain ⟨j,r⟩ := g
  exact ⟨i+j,by rw [Int.cast_add,p,r,mul_add]⟩

theorem Whole.mul (h : Whole u x) (g : Whole v y) : Whole (u*v) (x*y) := by
  obtain ⟨i,p⟩ := h
  obtain ⟨j,r⟩ := g
  exact ⟨i*j,by rw [Int.cast_mul,p,r,Nat.cast_mul]; ring⟩

theorem Whole.offset (h : Whole u x) (v : ℕ) : Whole (u*v) x := by
  simpa using h.mul (integer v 1)

theorem Whole.dilate (h : Whole u x) (v : ℕ) : Whole (v*u) x := by
  rw [Nat.mul_comm]; exact h.offset _

theorem Whole.sub (h : Whole u x) (g : Whole u y) : Whole u (x-y) := by
  obtain ⟨i,p⟩ := h
  obtain ⟨j,r⟩ := g
  exact ⟨i-j,by rw [Int.cast_sub,p,r,mul_sub]⟩

theorem Whole.divide (h : Whole u x) (p : 0 < v) : Whole (u*v) (x/v) := by
  obtain ⟨i,r⟩ := h
  refine ⟨i,?_⟩
  rw [r,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity : (v:ℝ) ≠ 0)]

theorem whole_sum {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, Whole q (f i)) : Whole q (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; apply whole_zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun a ha => h _ (mem_insert_of_mem ha))

end Cost

end
end LocalXII
