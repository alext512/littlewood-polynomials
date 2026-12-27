import LocalXII.FixedOdd

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

def along (a b j : ℕ) := Real.log (a*b^j:ℕ)

theorem along_eq (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    along a b j = Real.log a + j * Real.log b := by
  unfold along
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]

theorem along_top (ha : 0 < a) (hb : 1 < b) : Tendsto (along a b) atTop atTop := by
  have up : Tendsto (fun j : ℕ => (b:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
  unfold along
  simpa [Function.comp_def] using Real.tendsto_log_atTop.comp
    (up.const_mul_atTop (show 0 < (a:ℝ) by positivity))

theorem dyadic_size (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) (j : ℕ) :
    2^j ≤ T (a*b^j) := by
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 0 < a*b^j).ne').mp
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd even j) _)

theorem dyadic_room (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ along a b j / rho a b →
      k < T (a*b^j) ∧ j < r (a*b^j) k := by
  have less : ∀ᶠ j : ℕ in atTop, j^3 < 2^j := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3
      (by norm_num : (1:ℝ) < 2)).eventually_lt_const (by norm_num : (0:ℝ) < 1)] with j h
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < 2^j)).mp h
  have q := (rho_bounds a hb).1
  have high := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((Real.log a + Real.log b) / rho a b))
  filter_upwards [less,high,eventually_ge_atTop 2] with j h g big k hk
  have lim : k ≤ j^2 := by
    rw [along_eq ha hb] at hk
    have le : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have l := mul_le_mul_of_nonneg_left ((div_le_iff₀ q).mp g) (Nat.cast_nonneg (α:=ℝ) j)
    have m := le_mul_of_one_le_left (Real.log_natCast_nonneg a) le
    have i : (k:ℝ) ≤ (j:ℝ)^2 :=
      le_of_mul_le_mul_right (by nlinarith only [m,l,(le_div_iff₀ q).mp hk]) q
    exact_mod_cast i
  have sum : j^2+k < T (a*b^j) := by
    have z := Nat.mul_le_mul_left (j^2) big
    rw [pow_succ] at h
    have low := dyadic_size ha hb even j
    omega
  refine ⟨by omega,?_⟩
  have sp : T (a*b^j)-1-k < (r (a*b^j) k)^2 := (cut_break _).trans_le (spend_size _)
  by_contra! small
  have := Nat.pow_le_pow_left small 2
  omega

theorem dyadic_small (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ along a b j / rho a b →
      k < T (a*b^j) ∧ Real.log 2 / r (a*b^j) k < ε := by
  filter_upwards [dyadic_room ha hb even,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.log 2 / ε))]
    with j h g k hk
  obtain ⟨le,lt⟩ := h k hk
  have pos := r_pos (a*b^j) k
  refine ⟨le,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ pe).mp (g.trans_lt (by exact_mod_cast lt))

end Spec

end
end LocalXII
