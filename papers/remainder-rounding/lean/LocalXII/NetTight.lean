import LocalXII.NetLocalCost

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
theorem tight_window {w : ℕ} (large : W d ≤ w) (h : Signed L d) (g : GcdOf L d G) {F : ℝ[X]}
    (deg : F.natDegree < w) (dv : SignReserve.lifts ℝ G ∣ F) :
    ∃ Q : ℤ[X], G ∣ Q ∧ Q.natDegree < w ∧
      ∀ k < w, |F.coeff k - (SignReserve.lifts ℝ Q).coeff k| ≤ loss d (grain d) := by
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
  · intro k _
    have r := product_cost (d:=d) B L k (by rw [h.degree,grain]; nlinarith) h.unit_bound
    have t : |∑ i ∈ range (d+1), ((A i * expand ℝ (i+1) (SignReserve.lifts ℝ L)).coeff k -
        (SignReserve.lifts ℝ (R i)).coeff k)| ≤ ((d+1 : ℕ) : ℝ) * grain d := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range (d+1), (grain d : ℝ) := by
          apply sum_le_sum
          intro i hi
          have lt : (T i).natDegree < grain d := by
            unfold T grain
            rw [natDegree_expand,h.degree]
            exact Nat.lt_succ_of_le (Nat.mul_le_mul_left d (mem_range.mp hi))
          have ri := product_cost (A i) (T i) k lt (h.expand_bound i)
          have mapT : SignReserve.lifts ℝ (T i) = expand ℝ (i+1) (SignReserve.lifts ℝ L) := map_expand
          rw [mapT] at ri
          exact ri
        _ = _ := by simp
    rw [sum_sub_distrib] at t
    have hQ : SignReserve.lifts ℝ Q = SignReserve.lifts ℝ (roundPoly B * L) +
        ∑ i ∈ range (d+1), SignReserve.lifts ℝ (R i) := by
      unfold Q SignReserve.lifts
      rw [Polynomial.map_add,Polynomial.map_sum]
    rw [e,hQ,coeff_add,coeff_add,finset_sum_coeff,finset_sum_coeff,add_sub_add_comm]
    refine (abs_add _ _).trans ((add_le_add r t).trans ?_)
    unfold loss
    push_cast
    exact le_of_eq (by ring)

end Sampling

end
end LocalXII
