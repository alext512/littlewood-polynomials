import Sw.BitMoment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem compare_cube {f d : ℝ → ℝ} {a : ℝ} (f0 : f 0 = 0)
    (df : ∀ t, HasDerivAt f (d t) t) (b : ∀ t, |d t| ≤ a*t^2)
    (h : 0 ≤ a) (x : ℝ) :
    |f x + 2/3*a*x^3| ≤ a*|x|^3 := by
  let g (t : ℝ) := f t + a*x^2*t - (a/3)*t^3
  have der (t : ℝ) : HasDerivAt g (d t + a*x^2 - a*t^2) t := by
    have c : HasDerivAt (fun y : ℝ => y^3) (3*t^2) t := by
      convert (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (hasDerivAt_id' t)) using 1
      · funext y; ring
      · ring
    have e := ((df t).add ((hasDerivAt_id' t).const_mul (a*x^2))).sub
      (c.const_mul (a/3))
    convert e using 1
    ring
  have u (t : ℝ) (p : |t| ≤ |x|) : |d t + a*x^2 - a*t^2| ≤ a*x^2 := by
    have v := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs,sq_abs] at v
    obtain ⟨l,r⟩ := abs_le.mp (b t)
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left v h]
  have z := segment_bound der (x:=x) u
  rw [show g 0 = 0 by simp [g,f0],sub_zero,
    show g x = f x + 2/3*a*x^3 by unfold g; ring,
    mul_assoc a (x^2),← sq_abs x,←pow_succ] at z
  exact z

theorem cube_error {f d : ℝ → ℝ} {a : ℝ} (f0 : f 0 = 0)
    (df : ∀ t, HasDerivAt f (d t) t) (b : ∀ t, |d t| ≤ a*t^2)
    (h : 0 ≤ a) (x : ℝ) :
    |f x| ≤ a*|x|^3/3 := by
  have left := abs_le.mp (compare_cube f0 df b h x)
  have right := abs_le.mp (compare_cube (f:=fun t => -f t) (by simp [f0]) (fun t => (df t).neg)
    (fun t => by simpa only [abs_neg] using b t) h x)
  rw [abs_le]
  rcases le_or_gt 0 x with p|p
  · rw [abs_of_nonneg p] at left right ⊢
    constructor <;> linarith
  rw [abs_of_neg p] at left right ⊢
  constructor <;> linarith

theorem sin_approx (x : ℝ) : |x - sin x| ≤ |x|^3 / 6 := by
  have b (t : ℝ) : |1-cos t| ≤ (1/2)*t^2 := by
    have e : 1 - cos t = 2*sin (t/2)^2 := by
      have c := Real.cos_two_mul' (t/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c
      linarith [Real.sin_sq_add_cos_sq (t/2)]
    have p := pow_le_pow_left₀ (abs_nonneg _) (sine_upper (t/2)) 2
    rw [sq_abs,sq_abs] at p
    rw [e,abs_of_nonneg (by positivity)]
    linarith
  have y := cube_error (f:=fun t => t-sin t) (by simp)
    (fun t => (hasDerivAt_id' t).sub (sin_deriv t)) b (by norm_num) x
  linarith

theorem pi_short : π ≤ 16/5 := by
  have p := Real.pi_pos
  have z := (le_abs_self _).trans (sin_approx (π/6))
  rw [sin_pi_div_six,abs_of_pos (by positivity)] at z
  have c : π^3 ≤ (4:ℝ)^3 := pow_le_pow_left₀ p.le Real.pi_le_four 3
  have e : π ≤ 33/10 := by linarith
  linarith [pow_le_pow_left₀ p.le e 3]

end Coins
end Criteria

end
end Shortest.Frequency
