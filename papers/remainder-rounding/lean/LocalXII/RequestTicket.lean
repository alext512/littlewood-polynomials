import LocalXII.RequestWide

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Requests
open SignReserve Schedule Cost Resources
open scoped Matrix
variable {n d s q w b a i D k u v : ℕ} {e : Entry} {l : Book} {F : DetZ}
  {τ : ℕ → ℕ} {mode : Option ℤ} {L G : ℤ[X]} {x : Data}

/-- Prices count the actual determinant exchange for Reader.solve, including the reply.
The shared denominator is tabulated once for the call. -/
def one_entry (τ : ℕ → ℕ) (F : DetZ) (D : ℕ) (e : Entry) :=
  let P := cyclotomic e.s ℤ
  let g := before e.g e.s
  let Z := Cost.mult P (generator g D e.s)
  let a := Cost.vec P (fee g D e.s)
  let tag := fun M : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ =>
    τ (det M (F _ M))
  tag Z + ∑ j, tag (Z.updateCol j a)

def spanBits (D : ℕ) := wide D + matrixBits (wide D) + Cost.ticketBits (wide D)

theorem one_matrix (cd : ExactDet F) (cap : ∀ i, τ i ≤ i^a)
    {r : ℕ} (size : r ≤ wide D) (Z : Matrix (Fin r) (Fin r) ℤ)
    (le : ∀ i j, |Z i j| ≤ 2^matrixBits (wide D)) :
    τ (det Z (F _ Z)) ≤ (spanBits D+2)^(7*a) := by
  apply priced cap
  have sm := int_minor_bound Z le
  rw [Fintype.card_fin] at sm
  have bound : |F (Fin r) Z| ≤ 2^Cost.ticketBits (wide D) := by
    rw [cd (Fin r) Z]
    apply sm.trans
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.add_le_add_right size _) size)
  apply det_length _ le bound <;> simp only [Fintype.card_fin,spanBits] <;> omega

theorem entry_price (cd : ExactDet F) (cap : ∀ i, τ i ≤ i^a)
    (h : Small D e) :
    one_entry τ F D e ≤ (spanBits D+2)^(7*a+2) := by
  unfold one_entry
  dsimp only
  apply square_add (j:=7*a+1)
  · exact (one_matrix cd cap (wide_degree h).size _ (design_size h)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · apply column_pay (j:=7*a)
    · rw [Fintype.card_fin]
      exact (wide_degree h).size.trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    intro j
    apply one_matrix cd cap (wide_degree h).size
    intro i k
    by_cases q : k = j
    · subst k
      simpa using rhs_size h i
    · simpa [Matrix.updateCol,q,Function.update_of_ne q] using design_size h i k

def extension (τ : ℕ → ℕ) (F : DetZ) (D : ℕ) (l : Book) :=
  (l.map (one_entry τ F D)).sum

theorem extension_price (cd : ExactDet F) (cap : ∀ i, τ i ≤ i^a)
    (h : LeanBook D l) :
    extension τ F D l ≤ (spanBits D+2)^(7*a+3) := by
  rw [show 7*a+3 = 7*a+2+1 by omega,pow_succ']
  apply (list_sum l _ (d:=(spanBits D+2)^(7*a+2))
    (fun e he => entry_price cd cap (h.2 e he))).trans
  apply Nat.mul_le_mul_right
  have le := h.1
  unfold spanBits wide
  omega

end Requests

end
end LocalXII
