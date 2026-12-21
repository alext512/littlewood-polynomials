import Sw.SharpDispersion
import Sw.WideCost

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
set_option exponentiation.threshold 1024
open Symmetry

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L n : ℕ} {bad : Finset ℕ}
  {B H : ℝ}

theorem absorb (h : Cut k q L A) (height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (width : 4*L ≤ n) (sub : bad ⊆ range n)
    (low : 8*L^3*bad.card ≤ n) :
    energy n u ≤ 2*surplus n u bad := by
  have mass : (0:ℝ) ≤ energy n u := by unfold energy; positivity
  have price : (8:ℝ)*L^3*bad.card ≤ n := by exact_mod_cast low
  have pl : 0 < L := Nat.zero_lt_of_lt h.width
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cut : (n:ℝ)*∑ i ∈ bad, u i^2 ≤ bad.card*(4*(L:ℝ)^3*energy n u) := by
    rw [mul_sum]
    exact (sum_le_sum (s:=bad) (fun i hi =>
      dispersion h height p f near (mem_range.mp (sub hi)) width)).trans (by rw [sum_const,nsmul_eq_mul])
  have total : surplus n u bad + (∑ i ∈ bad, u i^2) = energy n u :=
    sum_sdiff sub
  apply le_of_mul_le_mul_left _ pn
  linarith only [cut,mul_le_mul_of_nonneg_right price mass,
    congrArg (fun y : ℝ => (n:ℝ)*y) total]

theorem off_small (h : Cut k q L A) (height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (width : 4*L ≤ n) (sub : bad ⊆ range n)
    (low : 8*L^3*bad.card ≤ n) (allowed : surplus n u bad ≤ B)
    (pos : 0 ≤ H) (slack : 8*(L:ℝ)^3*B ≤ n*H^2) :
    ∀ x < n, |u x| ≤ H := by
  intro x hx
  have xh := dispersion h height p f near hx width
  have E := absorb h height p f near width sub low
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_sq_le_sq _ pos
  rw [sq_abs]
  exact le_of_mul_le_mul_left
    (xh.trans ((mul_le_mul_of_nonneg_left (E.trans (mul_le_mul_of_nonneg_left allowed
      (by norm_num : (0:ℝ) ≤ 2))) (by positivity)).trans (by
        rw [show 4*(L:ℝ)^3*(2*B)=8*L^3*B by ring]; exact slack))) pn

theorem paper_38 (width : 4*2^88 ≤ n) (p : Repeats 923521 c)
    (hi : k ≤ 1028812880431) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (sub : bad ⊆ range n) (low : 2^299*bad.card ≤ n)
    (allowed : surplus n u bad ≤ 2^96 * Real.log n) :
    ∀ x < n, u x ^ 2 ≤ Wide.limit n := by
  obtain ⟨A,h,t⟩ := joint_blade hi
  have count : 8*(2^88)^3*bad.card ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by decide)) low
  have pn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide) width)
  have slack : 8*((↑(2^88:ℕ)):ℝ)^3*(2^96*Real.log n) ≤ n*(Real.sqrt (Wide.limit n))^2 := by
    rw [Real.sq_sqrt (Wide.proper n),Wide.limit,mul_div_cancel₀ _ pn.ne']
    push_cast
    exact le_of_eq (by ring)
  intro x hx
  have e := off_small h t p f near width sub count allowed (Real.sqrt_nonneg _) slack x hx
  have y := pow_le_pow_left₀ (abs_nonneg _) e 2
  rwa [sq_abs,Real.sq_sqrt (Wide.proper _)] at y

end Short

end
end Shortest.Frequency
