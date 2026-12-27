import F167.Target

/-! The dyadic search terminates. Its least successful power is the one used in the guards. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {r D j : ℕ}

theorem cap_pos (hr : 1 ≤ r) (j : ℕ) : 0 < capC r j := by
  unfold capC
  positivity

theorem code_size (hd : 2 ≤ D) (hr : 1 ≤ r) (hle : r ≤ D) :
    (1+2*(D+1)*capC r D)^r ≤ D^((4+(1+r+2*r))*r) := by
  have hh : D+D ≤ D^2 := by nlinarith
  have hc : capC r D ≤ D^(1+r+2*r) := by
    rw [capC,pow_add,pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul hle (Nat.pow_le_pow_left hd _))
      (Nat.pow_le_pow_left ((Nat.add_le_add_left hle _).trans hh) _)
  have he : 2*(D+1) ≤ D^3 := by
    rw [show (3:ℕ) = 1+2 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul hd (by omega)
  have ht : 1 ≤ 2*(D+1)*capC r D := Nat.mul_pos (by omega) (cap_pos hr _)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc _
      ≤ D*(2*(D+1)*capC r D) := by nlinarith
    _ ≤ D*(D^3*D^(1+r+2*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul he hc)
    _ = _ := by rw [pow_add D 4,pow_succ' D 3,mul_assoc]

theorem square_le (j : ℕ) (hj : 4 ≤ j) : j*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith

theorem fits_some (hs : ∃ U, Supported m U) (hr : 1 ≤ rankB m) :
    ∃ i : ℕ, Fits m (2^i) := by
  obtain ⟨U,hu⟩ := hs
  let r := rankB m
  let z := (4+(1+r+2*r))*r
  let i := z+U+r+4
  have hi : i < 2^i := Nat.lt_two_pow_self
  have hh : 4 ≤ i := by unfold i; omega
  have hD : 2 ≤ 2^i := by omega
  have hR : rankB m ≤ 2^i := by change r ≤ _; unfold i at *; omega
  refine ⟨i,hD,hR,fun t ht => hu t ?_,?_⟩
  · have : U ≤ i := by unfold i; omega
    omega
  · refine (code_size hD hr hR).trans_lt ?_
    change (2^i)^z < _
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    exact (Nat.mul_lt_mul_of_pos_left (show z < i by unfold i; omega) (by omega)).trans_le
      (square_le i hh)

theorem firstD_spec (hs : ∃ U, Supported m U) (hr : 1 ≤ rankB m) :
    Fits m (firstD m) ∧ (∃ i : ℕ, firstD m = 2^i) ∧
      ∀ j : ℕ, Fits m (2^j) → firstD m ≤ 2^j := by
  have h := fits_some hs hr
  rw [firstD,dif_pos h]
  exact ⟨Nat.find_spec h,⟨_,rfl⟩,fun j hj =>
    Nat.pow_le_pow_right (by decide) (Nat.find_min' h hj)⟩

end
end F167
