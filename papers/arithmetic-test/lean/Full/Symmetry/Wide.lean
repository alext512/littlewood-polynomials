import Symmetry.Scales

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The wide stencil controls every position. The medium stencil
then supplies a single global recurrence. -/

variable {t s k L Z n : ℕ} {u : Seq ℝ} {g : Seq ℤ}

def tiny (t : ℕ) := ((2:ℝ)^(313000*t))⁻¹

theorem tiny_pos (t : ℕ) : 0 < tiny t := by unfold tiny; positivity

theorem Setup.room_wide (h : Setup t s k L Z n) :
    2*(2^(100*t)*2^(655000*t)) ≤ n := by
  rw [← pow_add,← pow_succ']
  exact (n_two_le (by have := h.positive; omega : 100*t+655000*t+1 ≤ 657000*t)).trans h.lower

theorem wide_sq (p : 0 < t)
    (hs : (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t)) :
    ((2^(100*t):ℕ):ℝ) * (∑ i ∈ range n, u i ^ 2) <
      ((2^(655000*t):ℕ):ℝ) * (((2:ℝ)^(327000*t))⁻¹)^2 := by
  push_cast
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^(100*t)))
  rw [← pow_add,inv_pow,← pow_mul,← div_eq_mul_inv,lt_div_iff₀ (by positivity),← pow_add]
  exact r_two_lt (by omega)

theorem exact_sup (h : Setup t s k L Z n) (f : Plain k (u - liftZ g))
    (near : ∀ i < n, |u i| ≤ 1/2) (hs : (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t)) :
    ∀ x < n, |u x| ≤ tiny t := by
  have p := h.positive
  have fc := factorial_two 13
  rw [show 2^13 = (8192:ℕ) by decide,show 13*8192 = (106496:ℕ) by decide] at fc
  have c := (stencil_budget fc 1 (t/8)).mono
    (r_two_le (by omega : 106496*(t/8)+4 ≤ 14000*t))
  have w : (stencil 8192 (t/8) 1).natDegree ≤ 2^(100*t) := by
    refine (stencil_degree _ _ _).trans (linear_budget (d := 99) p ?_)
    rw [show height 8192 = 33550336 by decide]
    omega
  have eq : (2:ℝ)^(14000*t)*((2:ℝ)^(327000*t))⁻¹ = tiny t :=
    inv_product (by omega)
  have slack : (2:ℝ)^(14000*t)*((2:ℝ)^(327000*t))⁻¹ < 1/2 := by
    rw [eq]
    exact inv_two_lt_half (by omega : 1 < 313000*t)
  rw [← eq]
  exact uniform_small f near c (stencil_unit _ _) (stencil_order h.wide_order) w
    h.room_wide (by positivity) slack (wide_sq p hs)

theorem make_global (h : Setup t s k L Z n) (f : Plain k (u - liftZ g))
    (small : ∀ i < n, |u i| ≤ tiny t) :
    ∃ U : Seq ℝ, ∃ G : Seq ℤ,
      (∀ i < n, U i = u i) ∧ (∀ i < n, G i = g i) ∧
      Plain k (U - liftZ G) ∧ act (delta (29*L) ^ k) U = 0 := by
  have p := h.positive
  have fc := factorial_two 9
  rw [show 2^9 = (512:ℕ) by decide,show 9*512 = (4608:ℕ) by decide] at fc
  have c := stencil_budget fc 1 (29*t)
  have q : stencil 512 (29*t) 1 ∣ delta (29*L) ^ k :=
    stencil_period h.middle_order.le (one_dvd _) (fun i a b => by simpa using h.periods i a b)
  have cut : (2:ℝ)^(4608*(29*t)+4)*tiny t < 1 := by
    unfold tiny
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact r_two_lt (by omega)
  exact extend_recursion f (Nat.mul_pos (by decide) h.short) q
    (zero_stencil f (stencil_order h.middle_order.ge) c small (tiny_pos _).le cut)

end

end Symmetry
