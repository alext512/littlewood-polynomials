import Arithmetic.Glue

/-! Explicit bounds on every omitted coordinate. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m k n p : ℕ} {s : Finset ℕ} {G : ℤ[X]} {z : ℂ}

theorem fee_nonneg (k p : ℕ) : 0 ≤ fee k p := by unfold fee; positivity

theorem fee_le (hp : p.Prime) (k : ℕ) :
    fee k p ≤ 4 * (p:ℝ)^2 * Real.exp (score k p) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hφ : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have he : ((k/p.totient:ℕ):ℝ) * Real.log (p:ℝ) ≤ score k p := by
    rw [score,hp.minFac_eq,le_div_iff₀ hφ,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self k p.totient)
      (Real.log_natCast_nonneg _)
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_nat_mul,Real.exp_log hp0] at hh
  rw [fee,Nat.cast_pow,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(p:ℝ)^2)]

theorem Lone.fee (hp : Lone p s) (hs : Roster m k s) :
    fee k p ≤ (m:ℝ)^11 * Real.exp (score k p) := by
  have hm := hs.room.1
  have h0 := extra_le hm hs.room.2.1 hs.bound (hs.sub hp.mem)
  refine (fee_le hp.prime k).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h1 : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hp' : (p:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast h0
  exact (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hp' 2) (by positivity)
    (by positivity)).trans (by ring_nf; exact le_rfl)

theorem Restored.vanish (h : Restored m k n p G) (hp : Lone p s) (hs : Roster m k s)
    (hd : p ∣ n) (hz : IsPrimitiveRoot z p) :
    ∀ r ≤ mult m k p, pair ((orderPoly m k * G).map toC) z r = 0 := by
  have hu : cyclotomic p ℤ ^ (mult m k p + 1) ∣ orderPoly m k * G := by
    rw [pow_succ,hs.order]
    exact mul_dvd_mul (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun d => cyclotomic d ℤ ^ mult m k d) hp.mem) _) (h.1 hd)
  have he := Polynomial.map_dvd toC hu
  rw [Polynomial.map_pow,map_cyclotomic] at he
  exact fun r hr => (cycloC_pair hp.prime.pos _ _).mp he z hz r (Nat.lt_succ_of_le hr)

theorem Restored.price (h : Restored m k n p G) (hp : Lone p s) (hs : Roster m k s)
    (hd : ¬p ∣ n) (hz : IsPrimitiveRoot z p) :
    ‖pair ((orderPoly m k * G).map toC) z 0‖ ≤ (m:ℝ)^11 * Real.exp (score k p) := by
  rw [pair_zero,eval_toC]
  exact (h.2 hd z hz).trans (hp.fee hs)

end
end Arithmetic
