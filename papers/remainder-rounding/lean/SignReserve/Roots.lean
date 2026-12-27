import SignReserve.Gcd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement

namespace SignReserve
noncomputable section
open Polynomial Finset

variable {K : Type} [Field K] [CharZero K] {z : K} {s : ℕ}

theorem simple_power (hz : z ≠ 0) (hs : 0 < s) :
    rootMultiplicity z (expand K s (X - C (z^s))) = 1 := by
  let F : K[X] := expand K s (X - C (z^s))
  have ne : F ≠ 0 := (expand_ne_zero hs).mpr (monic_X_sub_C _).ne_zero
  have root : F.IsRoot z := by simp [F,IsRoot,expand_eval]
  have no : ¬(derivative F).IsRoot z := by
    unfold F
    rw [IsRoot,derivative_expand,derivative_sub,derivative_X,derivative_C,sub_zero]
    simp [hz,hs.ne']
  have a := (rootMultiplicity_pos ne).mpr root
  have b := derivative_rootMultiplicity_of_root root
  rw [rootMultiplicity_eq_zero no] at b
  change F.rootMultiplicity z = 1
  omega

theorem mult_simple {P : K[X]} (pn : P ≠ 0) (mp : P.rootMultiplicity z = 1) (k : ℕ) :
    rootMultiplicity z (P^k) = k := by
  induction k with
  | zero => rw [pow_zero,rootMultiplicity_eq_zero (by simp)]
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,mp]

theorem expand_mult (hz : z ≠ 0) (hs : 0 < s) {P : K[X]} (pn : P ≠ 0) :
    rootMultiplicity z (expand K s P) = rootMultiplicity (z^s) P := by
  obtain ⟨Q,h,n⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn (z^s)
  have he := congrArg (expand K s) h
  rw [map_mul,map_pow] at he
  have nz := (expand_ne_zero hs).mpr pn
  rw [he] at nz ⊢
  have no : ¬ (expand K s Q).IsRoot z := by
    rwa [IsRoot,expand_eval,← IsRoot,← dvd_iff_isRoot]
  rw [rootMultiplicity_mul nz,rootMultiplicity_eq_zero no,add_zero]
  exact mult_simple ((expand_ne_zero hs).mpr (monic_X_sub_C _).ne_zero)
    (simple_power hz hs) _

omit [CharZero K]

theorem power_order {d : ℕ} {P : K[X]} (ne : P ≠ 0) (degree : P.natDegree = d)
    (hz : z ≠ 0) (powers : ∀ i < d+1, P.IsRoot (z^(i+1))) :
    0 < orderOf z ∧ orderOf z ≤ d := by
  classical
  have size : P.roots.toFinset.card < (range (d+1)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans degree.le))
  have pigeon := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f:=fun i => z^(i+1)) (fun i hi =>
      Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (powers i (mem_range.mp hi))))
  obtain ⟨i,hi,j,hj,diff,eq⟩ := pigeon
  have aux (a b : ℕ) (ab : a < b) (hb : b < d+1)
      (ee : z^(a+1) = z^(b+1)) : 0 < orderOf z ∧ orderOf z ≤ d := by
    have e : z^(b-a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (a+1) hz)
      rw [← pow_add, show a+1+(b-a) = b+1 by omega, mul_one, ee]
    have fin := isOfFinOrder_iff_pow_eq_one.mpr ⟨b-a, by omega, e⟩
    exact ⟨fin.orderOf_pos,(orderOf_le_of_pow_eq_one (by omega) e).trans (by omega)⟩
  rcases lt_or_gt_of_ne diff with a|a
  · exact aux i j a (mem_range.mp hj) eq
  · exact aux j i a (mem_range.mp hi) eq.symm

/-- Divisibility tested one multiplicity at a time. -/
theorem dvd_from_mult [IsAlgClosed K] {P Q : K[X]} (pn : P ≠ 0) (qn : Q ≠ 0)
    (bound : ∀ z, P.IsRoot z → P.rootMultiplicity z ≤ Q.rootMultiplicity z) : P ∣ Q := by
  classical
  rw [Splits.dvd_iff_roots_le_roots (IsAlgClosed.splits P) pn qn, Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  by_cases root : P.IsRoot z
  · exact bound z root
  · rw [rootMultiplicity_eq_zero root]
    exact Nat.zero_le _

theorem mult_of_dvd {P Q : K[X]} (qn : Q ≠ 0) (dvd : P ∣ Q) (z : K) :
    P.rootMultiplicity z ≤ Q.rootMultiplicity z :=
  (le_rootMultiplicity_iff qn).mpr ((P.pow_rootMultiplicity_dvd z).trans dvd)

end
end SignReserve
