import Arithmetic.Mixture

/-! The two equivalent fixed-class formulations and explicit evaluation
of the column sums on an interval of progression indices. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n J k l u : ℕ} {a c : ℝ} {Q : ℤ[X]}

theorem order_monic_cap (hm : 2 ≤ m) (hk : k ≤ cap m) : (orderPoly m k).Monic := by
  rw [orderPoly_integer hm hk (allowed_eps hm)]
  have hl : (X-1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  exact (hl.pow k).mul (monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _)

theorem progression_test (hm : 2 ≤ m) (hk : k ≤ cap m) (ha : Allowed m a) (hc : 0 ≤ c)
    (n : ℕ) (r : Bool) (G : ℤ[X]) :
    let P := orderPoly m k
    let V := listPoly (retained m k a)
    let J := spacing (retained m k a)
    let A := Body.col (matrix n (P*V))
    let y := Body.target (rhs (P*V) (P*G))
    Feasible n r P V G c ↔ Admissible n r P V G ∧ Body.Mix A J k c y := by
  have hp := order_monic_cap hm hk
  have h := Body.along (hp.mul (list_monic _)) (spacing_multiple hm hk ha) n
  exact (feasible_iff_body hp (list_monic _) n r G c).trans (and_congr_right fun _ => h.mix hc)

theorem progression_sum_test (hm : 2 ≤ m) (hk : k ≤ cap m) (ha : Allowed m a) (hc : 0 ≤ c)
    (n : ℕ) (r : Bool) (G : ℤ[X]) :
    let P := orderPoly m k
    let V := listPoly (retained m k a)
    let J := spacing (retained m k a)
    let A := Body.col (matrix n (P*V))
    let y := Body.target (rhs (P*V) (P*G))
    Feasible n r P V G c ↔ Admissible n r P V G ∧
      ∃ z : ℕ → Body.Vector (P*V).natDegree,
        (∀ i < J, z i ∈ convexHull ℝ (Body.patterns A (Body.progression n J i) J k c)) ∧
          ∑ i ∈ range J, z i = y := by
  have hp := order_monic_cap hm hk
  have h := Body.along (hp.mul (list_monic _)) (spacing_multiple hm hk ha) n
  have hj : 0 < spacing (retained m k a) := spacing_pos fun _ hd => powers_primePow hd
  exact (feasible_iff_body hp (list_monic _) n r G c).trans
    (and_congr_right fun _ => h.sum_hull hj hc)

theorem progression_power_sums (hm : Q.Monic) (hq : Q ∣ (X^J-1)^(k+1)) (r i l u : ℕ) :
    (∑ t ∈ Ico l u, ((coord Q (r+J*t) i:ℤ):ℝ)) =
      ∑ h ∈ range (k+1), (sitePoly Q J k r i).coeff h * ∑ t ∈ Ico l u, (t:ℝ)^h := by
  simp only [← sitePoly_at hm hq,eval_eq_sum_range'
    (Nat.lt_succ.mpr (sitePoly_degree Q J k r i)),mul_sum]
  exact sum_comm

theorem progression_binomial_sums (hm : Q.Monic) (hq : Q ∣ (X^J-1)^(k+1))
    (r i : ℕ) (hl : l ≤ u) :
    (∑ t ∈ Ico l u, coord Q (r+J*t) i) = ∑ h ∈ range (k+1),
      ((u.choose (h+1):ℤ) - (l.choose (h+1):ℤ)) * (differenceTerm Q J r h).coeff i := by
  simp only [coord,progression_remainder hm hq,finset_sum_coeff,nsmul_eq_mul,coeff_natCast_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_mul]
  have he : ∑ t ∈ Ico l u, (t.choose h:ℤ) =
      (u.choose (h+1):ℤ) - (l.choose (h+1):ℤ) := by
    simpa [Nat.choose_succ_succ] using sum_Ico_sub (fun t => (t.choose (h+1):ℤ)) hl
  rw [he]

end
end Arithmetic
