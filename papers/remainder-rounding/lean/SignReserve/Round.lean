import SignReserve.Window
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SignReserve
open Finset Polynomial
noncomputable section

def roundPoly (A : ℝ[X]) : ℤ[X] := pack (A.natDegree+1) (fun i => ⌊A.coeff i⌋)

theorem round_degree (A : ℝ[X]) : (roundPoly A).natDegree ≤ A.natDegree :=
  Nat.le_of_lt_succ (pack_width (Nat.succ_pos _) _)

theorem round_coeff (A : ℝ[X]) (k : ℕ) :
    |(A - lifts ℝ (roundPoly A)).coeff k| ≤ 1 := by
  rw [coeff_sub,lift_coeff]
  by_cases hk : k < A.natDegree + 1
  · rw [roundPoly,pack_coeff _ hk,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (A.coeff k)]
  · have hn := round_degree A
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < k by omega),
        coeff_eq_zero_of_natDegree_lt (show (roundPoly A).natDegree < k by omega)]
    simp

theorem round_product (A : ℝ[X]) (P : ℤ[X]) (k w : ℕ)
    (hk : k < w) (small : ∀ i, |((P.coeff i : ℤ) : ℝ)| ≤ 1) :
    |(A * lifts ℝ P).coeff k - (lifts ℝ (roundPoly A * P)).coeff k| ≤ w := by
  rw [show lifts ℝ (roundPoly A * P) = lifts ℝ (roundPoly A) * lifts ℝ P
        from Polynomial.map_mul _,← coeff_sub,← sub_mul,coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ antidiagonal k, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul,lift_coeff]
      exact (mul_le_mul (round_coeff _ _) (small x.2) (abs_nonneg _) zero_le_one).trans
        (by simp)
    _ ≤ w := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Finset.Nat.card_antidiagonal]
      exact_mod_cast (show k+1 ≤ w from hk)

variable {d : ℕ} {L G : ℤ[X]}

theorem Signed.unit_bound (h : Signed L d) (i : ℕ) : |(L.coeff i : ℝ)| ≤ 1 := by
  rcases h.small i with eq|eq|eq <;> simp [eq]

theorem Signed.expand_bound (h : Signed L d) (i k : ℕ) :
    |((expand ℤ (i+1) L).coeff k : ℝ)| ≤ 1 := by
  rw [coeff_expand (Nat.succ_pos _) L]
  split
  · apply h.unit_bound
  · simp

theorem window_round {w : ℕ} (large : W d ≤ w) (h : Signed L d) (g : GcdOf L d G) {F : ℝ[X]}
    (deg : F.natDegree < w) (dv : lifts ℝ G ∣ F) :
    ∃ Q : ℤ[X], G ∣ Q ∧ Q.natDegree < w ∧
      ∀ k < w, |F.coeff k - (lifts ℝ Q).coeff k| ≤ loss d w := by
  obtain ⟨B,A,e,b,a⟩ := fitted large h g deg dv
  let T i := expand ℤ (i+1) L
  let R i := roundPoly (A i) * T i
  let Q := roundPoly B * L + ∑ i ∈ range (d+1), R i
  refine ⟨Q,?_,?_,?_⟩
  · apply dvd_add
    · exact dvd_mul_of_dvd_right g.base _
    · apply Finset.dvd_sum
      exact fun i hi => dvd_mul_of_dvd_right (g.divides i (mem_range.mp hi)) _
  · apply add_small
    · exact (natDegree_mul_le.trans (Nat.add_le_add (round_degree B) h.degree.le)).trans_lt b
    · apply small_sum ((W_pos d).trans_le large)
      intro i hi
      have mi := Nat.mul_le_mul_left d (show i+1 ≤ d+1 from mem_range.mp hi)
      have degT : (T i).natDegree = d*(i+1) := by unfold T; rw [natDegree_expand,h.degree]
      apply lt_of_le_of_lt (natDegree_mul_le (p := roundPoly (A i)) (q := T i))
      rw [degT]
      have := (round_degree (A i)).trans_lt (a i)
      unfold W at large
      nlinarith
  · intro k hk
    have r := round_product B L k w hk h.unit_bound
    have t : |∑ i ∈ range (d+1), ((A i * expand ℝ (i+1) (lifts ℝ L)).coeff k -
        (lifts ℝ (R i)).coeff k)| ≤ ((d+1 : ℕ) : ℝ) * w := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range (d+1), (w : ℝ) := by
          apply sum_le_sum
          intro i _
          have ri := round_product (A i) (T i) k w hk (h.expand_bound i)
          have mapT : lifts ℝ (T i) = expand ℝ (i+1) (lifts ℝ L) := map_expand
          rw [mapT] at ri
          exact ri
        _ = _ := by simp
    rw [sum_sub_distrib] at t
    have hQ : lifts ℝ Q = lifts ℝ (roundPoly B * L) +
        ∑ i ∈ range (d+1), lifts ℝ (R i) := by
      unfold Q lifts
      rw [Polynomial.map_add,Polynomial.map_sum]
    rw [e,hQ,coeff_add,coeff_add,finset_sum_coeff,finset_sum_coeff,add_sub_add_comm]
    refine (abs_add _ _).trans ((add_le_add r t).trans ?_)
    unfold loss
    push_cast
    exact le_of_eq (by ring)

end
end SignReserve
