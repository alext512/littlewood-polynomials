import LocalXII.RequestShape

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → κ → ℤ} {y : κ → ℤ} {B : Finset ι} {keys : List ι}
variable {fee : ℕ → ℕ}

/-- Run through the actual query sequence, counting repeated probes.
Recovery tabulates the common Gram determinant once and one replaced
matrix for each component. The cost function is charged on the encoded
size. At fee = id the sum measures the bit lengths themselves. -/
def solver (fee : ℕ → ℕ) (Q : Query) (F : DetZ) (B : Finset ι)
    (A : ι → κ → ℤ) (y : κ → ℤ) (keys : List ι) :=
  let work := ((queryList Q B A y keys).map fun p =>
    fee (lp (pinRows A p) (pinRhs y p))).sum
  let p := selectPins Q B A y keys
  let T := pinRows A p
  let U := fun i j => innerZ (T i) (T j)
  let v := fun j => innerZ (pinRhs y p) (T j)
  let cost := fun X₀ => fee (det X₀ (F ι X₀))
  work + (cost U + ∑ i, cost (Function.update U i v))

theorem list_sum {α : Type} (l : List α) (f : α → ℕ)
    (p : ∀ i ∈ l, f i ≤ d) : (l.map f).sum ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [add_comm]
    exact Nat.add_le_add (ih (fun t ht => p t (List.mem_cons_of_mem _ ht)))
      (p i (by simp))

theorem priced (charge : ∀ i, fee i ≤ i^a)
    (fit : b ≤ (e+2)^7) : fee b ≤ (e+2)^(7*a) := by
  rw [pow_mul]
  exact (charge b).trans (Nat.pow_le_pow_left fit _)

theorem basic (h : Budget Q B A y keys m k b) (sz : linear m k b ≤ e) :
    Fintype.card ι ≤ e ∧ k+2*m ≤ e ∧ b ≤ 2*e ∧ gramBits m k b ≤ 2*e ∧
      recoveryBits m k b ≤ 2*e := by
  have := h.1
  unfold linear at sz
  unfold gramBits
  omega

end Requests

end
end LocalXII
