import SignReserve.Dimensions
import SignReserve.Rational
import SignReserve.Coordinates

namespace SignReserve
open Finset Polynomial
noncomputable section

def coordBits (d n : ℕ) := minorBits d (rhsBits d n)
def lpBits (d n : ℕ) := rhsBits d n + coordBits d n

variable {ι : Type} {d r n b : ℕ} {D : DetFn r}

theorem floor_bound {x : ℝ} (h : |x| ≤ 2^b) : |⌊x⌋| ≤ 2^b := by
  obtain ⟨neg,pos⟩ := abs_le.mp h
  have eq : |(⌊x⌋:ℝ)| ≤ 2^b := by
    refine abs_le.mpr ⟨?_,(Int.floor_le _).trans pos⟩
    have low : -(2:ℤ)^b ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast neg)
    exact_mod_cast low
  exact_mod_cast eq

theorem Short.floor {x : ι → ℝ} (s : Short b x) (i : ι) : |⌊x i⌋| ≤ 2^b :=
  floor_bound (s.bound i)

theorem nat_lp (d n : ℕ) : (n:ℤ) ≤ 2^lpBits d n := by
  have t := (rhs_large d n).2
  exact (int_two n).le.trans (pow_le_pow_right₀ (by decide)
    (t.trans (Nat.le_add_right _ _)))

theorem IsDet.height (cd : IsDet D) (size : r ≤ d) {U : Fin r → ZV r}
    (cap : ∀ i j, |U i j| ≤ 2^rhsBits d n) :
    |D U| ≤ 2^coordBits d n := by
  rw [cd]
  have low := int_minor_bound (Matrix.of U) cap
  rw [Fintype.card_fin] at low
  exact low.trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul (Nat.add_le_add_right size _) size))

theorem IsDet.ratio (cd : IsDet D) (size : r ≤ d) {U : Fin r → ZV r}
    (cap : ∀ i j, |U i j| ≤ 2^rhsBits d n)
    (det : (rows U).det ≠ 0) {y : ZV r} (hy : ∀ j, |y j| ≤ 2^rhsBits d n) :
    Short (coordBits d n) (fun i => (coords D U y i:ℝ)) := by
  have nz : D U ≠ 0 := by
    have e : (D U:ℝ) = (rows U).det := by rw [cd,Int.cast_det]; rfl
    exact fun z => det (e.symm.trans (by rw [z,Int.cast_zero]))
  refine ⟨D U,nz,cd.height size cap,fun i => ⟨D (Function.update U i y),cd.height size ?_,?_⟩⟩
  · intro j k
    by_cases h : j = i
    · subst j; simpa using hy k
    · rw [Function.update_of_ne h]
      exact cap _ _
  · simp only [coords,Rat.cast_div,Rat.cast_intCast]
    rw [div_mul_cancel₀ _ (by exact_mod_cast nz)]

theorem col_cap {L G : ℤ[X]} (g : GcdOf L d G) (h : Signed L d)
    {i : ℕ} (hi : i < n) (j : Fin G.natDegree) :
    |column G i j| ≤ 2^rhsBits d n :=
  (entry_bound g h hi.le j).trans (pow_le_pow_right₀ (by decide) (rhs_large d n).1)

end
end SignReserve
