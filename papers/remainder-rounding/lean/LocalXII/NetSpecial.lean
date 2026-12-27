import LocalXII.NetReserve
import LocalXII.ExampleGcd
import LocalXII.TwoMoments

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo

theorem base_signed : Signed base 3 := by
  refine ⟨by decide,base_degree,by simp [base],by simp [base],?_⟩
  intro i
  rw [base_id]
  simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]
  by_cases small : i < 4
  · interval_cases i <;> norm_num
  · simp (disch := omega) only [if_neg,sub_zero,add_zero,or_true,true_or,eq_self_iff_true]

theorem base_gcd : GcdOf base 3 base := by
  refine ⟨base_monic,?_,fun P hp => by simpa using hp 0 (by decide)⟩
  intro i _
  simp only [base,_root_.map_mul,_root_.map_sub,map_one,expand_X,_root_.map_pow]
  rw [← pow_mul (X:ℤ[X]) (i+1) 2,mul_comm (i+1) 2,pow_mul]
  exact mul_dvd_mul (power_law _ _) (power_law _ _)

theorem base_divides (p : ℤ[X]) :
    base ∣ p ↔ (X-1)^2 ∣ p ∧ eval (-1) p = 0 := by
  have e : base = (X-1)^2 * (X-C (-1:ℤ)) := by rw [base,map_neg,map_one]; ring
  rw [e]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,by simp⟩
  · rintro ⟨⟨q,rfl⟩,eq⟩
    have root : q.IsRoot (-1) := by
      rw [eval_mul,eval_pow,eval_sub,eval_X,eval_one] at eq
      exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr root)

theorem small_moments (w : ℕ → ℤ) (n : ℕ) :
    base ∣ pack n w ↔
      (∑ i ∈ range n, w i) = 0 ∧
      (∑ i ∈ range n, w i * (i:ℤ)) = 0 ∧
      (∑ i ∈ range n, w i * (-1:ℤ)^i) = 0 := by
  change base ∣ Obstruction.polynomial n w ↔ _
  rw [base_divides,Tracks.binomial_iff]
  have e : eval (-1) (Obstruction.polynomial n w) = ∑ i ∈ range n, w i * (-1:ℤ)^i := by
    change eval (-1) (pack n w) = _
    simp [pack,eval_finset_sum]
  rw [e,← and_assoc]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by decide),by simpa using h 1 (by decide)⟩
  · rintro ⟨a,b⟩ r hr
    interval_cases r
    · simpa using a
    · simpa using b

theorem moments_reserve {n q : ℕ} (hq : q.Prime) (qd : 3 < q)
    {B : Finset ℕ} (bs : B ⊆ range n) (long : 16*3^2*(J 3 q n+B.card+1) ≤ n) :
    ∃ S : Finset ℕ, Works (column base) 3 n (J 3 q n) B S :=
  Sampling.literal base_gcd base_signed hq qd bs long

end Demo

end
end LocalXII
