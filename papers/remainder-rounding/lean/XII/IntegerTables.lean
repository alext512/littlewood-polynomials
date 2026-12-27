import XII.BinaryPower

/-! Exact integer verification of a candidate and the right-hand side widths, including the reflected center. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k i : ℕ} {a : Bool} {R : ℤ[X]} {c : ℝ}

/-- The integer part of the test with only n, k, degree, reflection flag,
the d low coefficients of the monic modulus and the d-entry candidate. -/
def verify (n k d : ℕ) (a : Bool) (f R : Vec) : Bool :=
  run n k d a R (origin n k d a f) (fun j => (table d f j).1)

theorem verify_spec (h : Guards n k) (a : Bool) (R : ℤ[X]) :
    verify n k (modulus n k).natDegree a (modulus n k).coeff R.coeff = test n k a R := by
  simp only [verify,test,origin_spec h,table_spec h.toRange,registers,encode]
  rfl

theorem verify_iff (h : Guards n k) (hc : c ≤ 1) :
    Test n k a c ↔ ∃ R : ℤ[X], R.natDegree < (modulus n k).natDegree ∧
      Size (digitBound n k) R ∧
      verify n k (modulus n k).natDegree a (modulus n k).coeff R.coeff = true ∧
      RealImage n k c R := by
  simp only [verify_spec h]
  exact check_remainder h hc

theorem center_size (h : Guards n k) (a : Bool) :
    Size (digitBound n k) (center n k a %ₘ modulus n k) := by
  have hw : (center n k a).natDegree < n := by
    apply fold_degree
    rw [← word_const]
    apply (word_degree _ _).trans_lt
    have := h.independent_pos a
    have := independent_le n a
    omega
  apply h.real_bound (le_refl 1)
  refine ⟨(center n k a).map toReal,natDegree_map_le.trans_lt hw,?_,?_⟩
  · intro j hj
    rw [center_formula h.even,coeff_map,coeff_add,coeff_C_mul,coeff_sub,ones_at,ones_at]
    by_cases hj' : j < independent n a
    · simp [hj,hj',toReal]
    simp [hj,hj',toReal]
  rw [map_modByMonic _ h.monic]

theorem rhs_width (h : Guards n k) (a : Bool) (hr : Size (digitBound n k) R) (i : ℕ) :
    let b := R.coeff i - origin n k (modulus n k).natDegree a (modulus n k).coeff i
    fits n k b ∧ fits n k (b/2) := by
  dsimp only
  rw [origin_spec h]
  have h1 : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  have h2 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)
  rw [pow_one] at h2
  have ha := abs_le.mp (hr i)
  have hb := abs_le.mp (center_size h a i)
  exact ⟨h.fits_width (abs_le.mpr (by omega)),h.fits_width (abs_le.mpr (by omega))⟩

end
end XII.Binary
