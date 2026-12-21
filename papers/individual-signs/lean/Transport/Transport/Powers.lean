import Transport.Alternating

/-! Expand one affine factor at a time. The sum of the exponents and the
remaining power stays below the same strict threshold. -/
namespace Transport

open Finset

variable {d : ℕ}

def raiseAt (e : Fin d → ℕ) (i j : Fin d) : ℕ :=
  e j + if j = i then 1 else 0

theorem raised_sum (e : Fin d → ℕ) (i : Fin d) :
    (∑ j, raiseAt e i j) = (∑ j, e j) + 1 := by
  simp [raiseAt, sum_add_distrib]

theorem raised_product (x : Fin d → ℤ) (e : Fin d → ℕ) (i : Fin d) (σ : Rearr d) :
    monomial x (raiseAt e i) σ = monomial x e σ * x (σ i) := by
  have one (j : Fin d) : x (σ j) ^ (if j = i then 1 else 0 : ℕ) =
      if j = i then x (σ j) else 1 := by split <;> simp
  simp only [monomial, raiseAt, pow_add, prod_mul_distrib, one, prod_ite_eq',
    mem_univ, if_true]

def reading (c : ℤ) (a x : Fin d → ℤ) (σ : Rearr d) : ℤ :=
  c + ∑ i, a i * x (σ i)

def mixed (c : ℤ) (a x : Fin d → ℤ) (e : Fin d → ℕ) (h : ℕ) (σ : Rearr d) : ℤ :=
  parity σ * monomial x e σ * reading c a x σ ^ h

theorem expand_one (c : ℤ) (a x : Fin d → ℤ) (e : Fin d → ℕ) (h : ℕ) (σ : Rearr d) :
    mixed c a x e (h + 1) σ =
      c * mixed c a x e h σ + ∑ i, a i * mixed c a x (raiseAt e i) h σ := by
  simp only [mixed, pow_succ, raised_product]
  rw [show reading c a x σ = c + ∑ i, a i * x (σ i) from rfl, mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    ring

theorem mixed_cancel (c : ℤ) (a x : Fin d → ℤ) (e : Fin d → ℕ) (h : ℕ)
    (bound : (∑ i, e i) + h < d.choose 2) :
    ∑ σ : Rearr d, mixed c a x e h σ = 0 := by
  induction h generalizing e with
  | zero =>
    simpa only [mixed, pow_zero, mul_one] using alternation x e (by omega)
  | succ h ih =>
    simp only [expand_one, sum_add_distrib]
    rw [← mul_sum, ih e (by omega), mul_zero, zero_add, sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum, ih (raiseAt e i) (by rw [raised_sum]; omega), mul_zero]

/-- Equation (10), allowing arbitrary integer tuple values and constant term. -/
theorem eq10 (c : ℤ) (a x : Fin d → ℤ) (h : ℕ) (bound : h < d.choose 2) :
    ∑ σ : Rearr d, parity σ * (c + ∑ i, a i * x (σ i)) ^ h = 0 := by
  simpa [mixed, monomial, reading] using mixed_cancel c a x (fun _ => 0) h (by simpa using bound)

end Transport
