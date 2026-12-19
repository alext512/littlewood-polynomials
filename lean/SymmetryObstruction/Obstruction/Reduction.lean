import Obstruction.Cyclic

namespace Obstruction
open Finset

/-! A remainder modulo the monic period polynomial is an ordinary
integer polynomial of degree less than p. -/

open Polynomial
noncomputable section

variable {p r s n : ℕ} {u : Word}

theorem period_monic (h : 0 < p) : Monic (period p) := by
  simpa [period] using monic_X_pow_sub_C (1:ℤ) h.ne'

theorem period_degree (h : 0 < p) : (period p).degree = p := by
  simpa [period] using degree_X_pow_sub_C h (1:ℤ)

theorem deg_mul (a : ℤ) (V : ℤ[X]) : (C a * V).degree ≤ V.degree := by
  exact degree_mul_le _ _ |>.trans
    ((add_le_add_right (show (C a).degree ≤ 0 from degree_C_le) _).trans_eq (zero_add _))

theorem deg_lt (n : ℕ) (u : Word) : (polynomial n u).degree < n := by
  rw [polynomial]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
  intro j hj
  apply lt_of_le_of_lt (deg_mul _ _)
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (mem_range.mp hj)

theorem scale_mod (h : 0 < p) (a : ℤ) (V : ℤ[X]) :
    (C a * V) %ₘ period p = C a * (V %ₘ period p) := by
  have hd : period p ∣ C a * V - C a * (V %ₘ period p) := by
    rw [← mul_sub, modByMonic_eq_sub_mul_div _ (period_monic h), sub_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [modByMonic_eq_of_dvd_sub (period_monic h) hd]
  exact (modByMonic_eq_self_iff (period_monic h)).mpr
    ((deg_mul _ _).trans_lt (degree_modByMonic_lt _ (period_monic h)))

theorem red_period (hp : Nat.Prime p) :
    red p (expandAtOne (period p)) = X^p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [period, map_sub, map_pow, map_one,
    show expandAtOne X = X+1 by simp [expandAtOne],
    map_sub, map_pow, map_one, map_add, map_one,
    show red p X = X by simp [red], add_pow_char _ _ (p := p), one_pow, add_sub_cancel_right]

theorem low_remainder (hp : Nat.Prime p) (hr : r ≤ p) (V : ℤ[X]) :
    X^r ∣ red p (expandAtOne ((D^r * V) %ₘ period p)) := by
  rw [modByMonic_eq_sub_mul_div _ (period_monic hp.pos), map_sub, map_mul, map_mul,
      map_pow, expand_D, map_sub, map_mul, map_mul, map_pow, red_period hp,
      show red p X = X by simp [red]]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _)

end

end Obstruction
