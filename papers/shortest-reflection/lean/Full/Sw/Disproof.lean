import Sw.Counter

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve

variable {n : ℕ}

def toWord (x : Fin n → ℤ) : Word :=
  fun i => if hi : i < n then x ⟨i,hi⟩ else 0

theorem finite_poly (x : Fin n → ℤ) :
    poly n (toWord x) = ∑ i : Fin n, C (x i)*X^i.val := by
  rw [poly,Obstruction.polynomial,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [toWord]

theorem finite_signed (x : Fin n → ℤ) {σ : ℤ}
    (h : ∀ i, x (Fin.rev i) = σ*x i) :
    Reflection.Signed n σ (toWord x) := by
  intro j hj
  have t : Reflection.turn n j < n := by unfold Reflection.turn; omega
  simp only [toWord,dif_pos t,dif_pos hj]
  have a : (⟨Reflection.turn n j,t⟩ : Fin n) = Fin.rev ⟨j,hj⟩ := by
    apply Fin.ext
    simp only [Reflection.turn,Fin.rev]
    omega
  rw [a]
  exact h ⟨j,hj⟩

theorem direct {B r : ℕ}
    (wit : ∃ f, Reflection.Signs (3*B) f ∧ (X-1)^r ∣ poly (3*B) f ∧ ¬(X-1)^(r+1) ∣ poly (3*B) f)
    (lo : ∀ m, 0 < m → ∀ f, Reflection.Signs m f → (X-1)^r ∣ poly m f →
      3*B ≤ m ∧ (EitherSign m f → 4*B ≤ m)) :
    (∃ x : Fin (3*B) → ℤ, (∀ i, x i=1 ∨ x i= -1) ∧
      (X-1)^r ∣ (∑ i : Fin (3*B), C (x i)*X^i.val) ∧
      ¬(X-1)^(r+1) ∣ (∑ i : Fin (3*B), C (x i)*X^i.val)) ∧
    (∀ m : ℕ, 0 < m → ∀ y : Fin m → ℤ, (∀ i, y i=1 ∨ y i= -1) →
      (X-1)^r ∣ (∑ i : Fin m, C (y i)*X^i.val) →
        3*B ≤ m ∧ ∀ σ : ℤ, σ=1 ∨ σ= -1 → (∀ i, y (Fin.rev i) = σ*y i) → 4*(3*B) ≤ 3*m) := by
  obtain ⟨f,s,d,b⟩ := wit
  refine ⟨?_,?_⟩
  · have eq : poly (3*B) f = ∑ i : Fin (3*B), C (f i.val)*X^i.val := by
      rw [poly,Obstruction.polynomial,← Fin.sum_univ_eq_sum_range]
    exact ⟨fun i => f i.val,fun i => s _ i.isLt,by rw [←eq]; exact d,by rw [←eq]; exact b⟩
  intro m pm y signs o
  have g : Reflection.Signs m (toWord y) := fun j hj => by
    rw [toWord,dif_pos hj]; exact signs _
  have both := lo m pm _ g (by rw [finite_poly]; exact o)
  refine ⟨both.1,fun σ es rflx => ?_⟩
  have w := finite_signed y rflx
  have z : EitherSign m (toWord y) := by
    rcases es with rfl|rfl
    · exact .inl w
    exact .inr w
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (both.2 z)

/-- Literal finite words, both signs, exact attainment and all shorter lengths. -/
theorem disproof :
    ∃ n r : ℕ, n=3*large ∧ 0 < n ∧ 1028812403774 ≤ r ∧ r < n ∧
    (∃ x : Fin n → ℤ, (∀ i, x i=1 ∨ x i= -1) ∧
      (X-1)^r ∣ (∑ i : Fin n, C (x i)*X^i.val) ∧
      ¬(X-1)^(r+1) ∣ (∑ i : Fin n, C (x i)*X^i.val)) ∧
    (∀ m : ℕ, 0 < m → ∀ y : Fin m → ℤ, (∀ i, y i=1 ∨ y i= -1) →
      (X-1)^r ∣ (∑ i : Fin m, C (y i)*X^i.val) →
        n ≤ m ∧ ∀ σ : ℤ, σ=1 ∨ σ= -1 → (∀ i, y (Fin.rev i) = σ*y i) → 4*n ≤ 3*m) := by
  obtain ⟨r,h,u,f,lo⟩ := polynomial_counterexample
  exact ⟨3*large,r,rfl,Nat.mul_pos (by decide) large_window.positive,h,u,direct f lo⟩

end
end Shortest.Frequency
