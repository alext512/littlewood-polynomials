import LocalXII.Rate
import LocalXII.Prices

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m b : ℕ → ℕ} {n D s l : ℕ} {A : ℝ}

/-- The ℓ¹ bound for installing one more copy at s. -/
def charge (b : ℕ → ℕ) (D n s : ℕ) :=
  4 * (s.totient:ℝ)^2 * (s:ℝ)^(b s) * cross b D s * rate n (b s)

theorem charge_nonneg (b : ℕ → ℕ) (D n s : ℕ) : 0 ≤ charge b D n s := by
  unfold charge
  have hc := F167.cross_pos b D s
  have := rate_nonneg n (b s)
  positivity

theorem charge_gain (hs : s ∈ Icc 1 D) (here : b s = m s+l) (size : b s ≤ D)
    (budget : ∀ t ∈ Icc 1 D, b t * t.totient ≤ m t * t.totient + (l+1) * s.totient) :
    charge b D n s ≤ 4 * (D:ℝ)^8 * priceAt m n D s * (18 * (D:ℝ)^7 / n)^l := by
  have le : (s:ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hs).2
  have tot : (s.totient:ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
  have sq : (s.totient:ℝ)^2 ≤ s * (D:ℝ) := by
    rw [sq]
    exact mul_le_mul tot (tot.trans le) (by positivity) (by positivity)
  have cost := cross_growth hs budget
  have sp : (s:ℝ)^(b s) ≤ (s:ℝ)^(m s) * (D:ℝ)^l := by
    rw [here,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le _) (by positivity)
  have rr : rate n (b s) ≤ rate n (m s) * (18 * (D:ℝ) / n)^l := by
    rw [here]; exact rate_raise n (here ▸ size)
  have kn := F167.cross_pos m D s
  have rn := rate_nonneg n (m s)
  unfold charge
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left sq
    (by norm_num : (0:ℝ) ≤ 4)) sp (by positivity) (by positivity)) cost
    (F167.cross_pos _ _ _).le (by positivity)) rr (rate_nonneg _ _) (by positivity)).trans ?_
  change _ ≤ 4 * (D:ℝ)^8 * ((s:ℝ)^(m s+1) * rate n (m s) * cross m D s) * _
  rw [show 5*(l+1)+1 = 6+5*l by omega,pow_add (D:ℝ),pow_mul (D:ℝ) 5 l,pow_succ (s:ℝ)]
  have pd : 1 ≤ D := (mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2
  have more : (D:ℝ)^6 ≤ (D:ℝ)^7 := pow_le_pow_right₀ (by exact_mod_cast pd) (by omega)
  calc
    _ ≤ 4 * (s * (D:ℝ)) * ((s:ℝ)^m s * (D:ℝ)^l) *
         (cross m D s * ((D:ℝ)^7 * ((D:ℝ)^5)^l)) * (rate n (m s)*(18*D/(n:ℝ))^l) := by
           gcongr
    _ = _ := by ring

theorem charge_cap (hs : s ∈ Icc 1 D) (here : b s = m s+l) (size : b s ≤ D)
    (budget : ∀ t ∈ Icc 1 D, b t * t.totient ≤ m t * t.totient + (l+1) * s.totient)
    (long : 100*D^7 ≤ n) (price : priceAt m n D s ≤ A) :
    charge b D n s ≤ 4 * (D:ℝ)^8 * A := by
  have one := mem_Icc.mp hs
  have gain := pow_le_one₀ (by positivity) (gain_small (one.1.trans one.2) long) (n:=l)
  have pp : 0 ≤ priceAt m n D s := by
    change 0 ≤ (s:ℝ)^(m s+1) * rate n (m s) * cross m D s
    exact mul_nonneg (mul_nonneg (by positivity) (rate_nonneg _ _)) (F167.cross_pos _ _ _).le
  exact (charge_gain hs here size budget).trans ((mul_le_of_le_one_right
    (mul_nonneg (by positivity) pp) gain).trans (mul_le_mul_of_nonneg_left price (by positivity)))

end
end LocalXII
