import Symmetry.Size
import Mathlib.LinearAlgebra.Vandermonde

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The determinant of the powers of X gives a short, high-order stencil.
Only the pair differences are retained. The monomial factor is harmless. -/

def height (m : ℕ) := m*(m-1)/2
def vand (m d : ℕ) : ℤ[X] :=
  ∏ i : Fin m, ∏ j ∈ Ioi i, delta (d*(j.val-i.val))

theorem pairs (m : ℕ) : (∑ i : Fin m, (Ioi i).card) = height m := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i),
    sum_range_reflect (fun i => i), height, ← sum_range_id_mul_two]
  omega

theorem vand_constant {d : ℕ} (m : ℕ) (p : 0 < d) :
    (vand m d).coeff 0 = (-1:ℤ)^height m := by
  change constantCoeff (vand m d) = _
  rw [vand,map_prod,← pairs,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [map_prod,← prod_const]
  apply prod_congr rfl
  intro j hj
  have pos : 0 < d*(j.val-i.val) := Nat.mul_pos p (Nat.sub_pos_of_lt ((show i < j from mem_Ioi.mp hj)))
  have pp := mul_ne_zero_iff.mp pos.ne'
  simp [delta, pp.1, pp.2]

theorem vand_order (m d : ℕ) : (delta d)^height m ∣ vand m d := by
  rw [vand,← pairs,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun _ _ => delta_dvd (dvd_mul_right _ _)

theorem vand_period {m d b : ℕ}
    (h : ∀ i, 0 < i → i < m → d*i ∣ b) : vand m d ∣ (delta b)^height m := by
  rw [vand,← pairs,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_const]
  refine prod_dvd_prod_of_dvd _ _ fun j hj => delta_dvd (h _ ?_ ?_)
  · exact Nat.sub_pos_of_lt ((show i < j from mem_Ioi.mp hj))
  · exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt

theorem vand_degree (m d : ℕ) : (vand m d).natDegree ≤ height m * (d*m) := by
  rw [vand,← pairs,Finset.sum_mul]
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioi i, d*m :=
      sum_le_sum fun j _ => (delta_le _).trans
        (Nat.mul_le_mul_left d ((Nat.sub_le j.val i.val).trans j.isLt.le))
    _ = _ := by simp

theorem vand_det (m d : ℕ) : ∃ t,
    (Matrix.vandermonde (fun i : Fin m => (X:ℤ[X])^(d*i.val))).det = X^t * vand m d := by
  refine ⟨∑ i : Fin m, ∑ _ ∈ Ioi i, d*i.val, ?_⟩
  rw [Matrix.det_vandermonde, vand, ← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have e : i.val ≤ j.val := (show i.val < j.val from (show i < j from mem_Ioi.mp hj)).le
  rw [delta,mul_sub,mul_one,← pow_add,← Nat.mul_add,Nat.add_sub_of_le e]

theorem vand_budget (m d : ℕ) : Budget (vand m d) (m.factorial:ℝ) := by
  obtain ⟨t,eq⟩ := vand_det m d
  apply Budget.unshift (e := t)
  rw [← eq, Matrix.det_apply']
  have c : ∀ σ : Equiv.Perm (Fin m), σ ∈ univ →
      Budget (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ∏ i : Fin m, (Matrix.vandermonde (fun i : Fin m => (X:ℤ[X])^(d*i.val))) (σ i) i) 1 := by
    intro σ _
    simp only [Matrix.vandermonde_apply, ← pow_mul, prod_pow_eq_pow_sum]
    rw [← Polynomial.C_eq_intCast]
    have b : Budget (C (Equiv.Perm.sign σ : ℤ)) 1 := by
      have z := Budget.coeff (Equiv.Perm.sign σ : ℤ)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using z
    simpa only [one_mul] using b.mul (Budget.power (∑ i : Fin m, d*(σ i).val*i.val))
  simpa [Fintype.card_perm] using Budget.sum univ _ c (by norm_num)

end

end Symmetry
