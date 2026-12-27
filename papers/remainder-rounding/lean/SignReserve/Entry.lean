import SignReserve.Column
import SignReserve.Height

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d n i : ℕ}

theorem recurrence (g : GcdOf L d G) (h : Signed L d) (a : ℕ) :
    column G (a+G.natDegree) = -∑ i ∈ range G.natDegree, G.coeff i • column G (a+i) := by
  have zero : ∑ i ∈ range (G.natDegree+1), G.coeff i • column G (a+i) = 0 := by
    apply toR_inj
    simp only [toR_sum,toR_smul,toR_zero]
    apply (comb_zero g h _ (fun i => a+i) (fun i => (G.coeff i:ℝ))).mpr
    have e : (∑ i ∈ range (G.natDegree+1), C (G.coeff i:ℝ) * X^(a+i)) =
        X^a * lifts ℝ G := by
      have deg : (lifts ℝ G).natDegree < G.natDegree+1 := by rw [lift_degree]; omega
      conv_rhs => rw [← pack_back deg,pack,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [lift_coeff,pow_add]
      ring
    rw [e]
    exact dvd_mul_left _ _
  rw [sum_range_succ,g.monic.coeff_natDegree,one_smul,add_comm] at zero
  exact eq_neg_of_add_eq_zero_left zero

theorem entry_bound (g : GcdOf L d G) (h : Signed L d) (hi : i ≤ n)
    (j : Fin G.natDegree) : |column G i j| ≤ 2^entryBits d n := by
  have init (k b : ℕ) (hk : k < G.natDegree) : |column G k j| ≤ 2^b := by
    rw [init_col g hk]
    split
    · rw [abs_one]; exact one_le_pow₀ (by decide)
    · rw [abs_zero]; positivity
  induction n generalizing i with
  | zero => exact init _ _ (by have := (g.rank h).1; omega)
  | succ n ih =>
    by_cases small : i < G.natDegree
    · exact init _ _ small
    let a := i-G.natDegree
    have eq : i = a+G.natDegree := by unfold a; omega
    rw [eq,recurrence g h,Pi.neg_apply,abs_neg,sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ range G.natDegree, (2:ℤ)^gcdBits d * 2^entryBits d n := by
        apply sum_le_sum
        intro k hk
        have := mem_range.mp hk
        rw [Pi.smul_apply,smul_eq_mul,abs_mul]
        exact mul_le_mul (g.height h k) (ih (by omega)) (abs_nonneg _) (by positivity)
      _ ≤ 2^d * ((2:ℤ)^gcdBits d * 2^entryBits d n) := by
        rw [sum_const,card_range,nsmul_eq_mul]
        have := (g.rank h).2
        have := int_two d
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (2:ℤ)^entryBits d (n+1) := by
        unfold entryBits
        rw [← pow_add,← pow_add,← add_assoc,Nat.mul_succ,add_comm _ ((d+gcdBits d)*n)]

theorem real_bound (g : GcdOf L d G) (h : Signed L d) (hi : i ≤ n)
    (j : Fin G.natDegree) : |realCol (column G) i j| ≤ 2^entryBits d n := by
  simp only [realCol,toR]
  exact_mod_cast entry_bound g h hi j

end
end SignReserve
