import Biased.Angles

namespace Biased
open Finset

/-! The lower chord of sine on a quarter period.
Use midpoint concavity and repeated bisection. -/

noncomputable section
open Real

theorem midpoint (x y : ℝ) (h : 0 ≤ (x+y)/2) (l : (x+y)/2 ≤ π) :
    sin x + sin y ≤ 2*sin ((x+y)/2) := by
  let m := (x+y)/2
  let d := (x-y)/2
  have b : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi h l
  have e : sin x + sin y = 2*sin m*cos d := by
    calc
      _ = sin (m+d) + sin (m-d) := by
        rw [show m+d=x by unfold m d; ring,show m-d=y by unfold m d; ring]
      _ = _ := by rw [sin_add,sin_sub]; ring
  exact e.trans_le (mul_le_of_le_one_right (by positivity) (cos_le_one _))

theorem approx_chord (n : ℕ) {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1/2) :
    2*u ≤ sin (π*u) + (1/2:ℝ)^n := by
  have p := pi_pos
  have l : 0 ≤ π*u := by positivity
  have t : π*u ≤ π := mul_le_of_le_one_right p.le (by linarith)
  induction n generalizing u with
  | zero =>
    rw [pow_zero]
    linarith [sin_nonneg_of_nonneg_of_le_pi l t]
  | succ n ih =>
    rw [pow_succ]
    rcases le_total u (1/4) with k|k
    · have h := ih (u := 2*u) (by linarith) (by linarith) (by positivity) (by nlinarith)
      have e : (π*(2*u)+0)/2 = π*u := by ring
      have m := midpoint (π*(2*u)) 0 (by rwa [e]) (by rwa [e])
      rw [e,sin_zero] at m
      linarith
    · have h := ih (u := 2*u-1/2) (by linarith) (by linarith)
        (mul_nonneg p.le (by linarith)) (mul_le_of_le_one_right p.le (by linarith))
      have e : (π*(2*u-1/2)+π/2)/2 = π*u := by ring
      have m := midpoint (π*(2*u-1/2)) (π/2) (by rwa [e]) (by rwa [e])
      rw [e,sin_pi_div_two] at m
      linarith

theorem chord {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1/2) : 2*u ≤ sin (π*u) := by
  by_contra! h
  obtain ⟨n,t⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/2:ℝ) < 1)
  linarith [approx_chord n a b]

theorem sine_lower {u : ℝ} (b : |u| ≤ 1/2) : 2*|u| ≤ |sin (π*u)| := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at b ⊢
    exact (chord h b).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at b ⊢
    have d := chord (neg_nonneg.mpr h) b
    rw [mul_neg π u,sin_neg] at d
    exact d.trans (neg_le_abs _)

end

end Biased
