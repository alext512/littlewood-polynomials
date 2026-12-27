import LocalXII.FixedRate
import LocalXII.Necessary

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

theorem progression_ceiling {w : ℕ → ℤ} (ha : 0 < a) (hb : 0 < b)
    (hw : Obstruction.Signs (a*b^j) w)
    (ord : (X-1)^k ∣ Obstruction.polynomial (a*b^j) w) :
    (k:ℝ) ≤ Real.log (a*b^j:ℕ) / rho a b := by
  have pos := (rho_bounds a hb).1
  have pn : 0 < ((a*b^j:ℕ):ℝ) := by positivity
  apply (le_div_iff₀ pos).mpr
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [Nat.cast_zero,zero_mul]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ a*b^j from by
      exact Nat.mul_pos ha (pow_pos hb j)))
  exact (fixed_lower ha hb hk j).trans
    ((Real.le_log_iff_exp_le pn).mpr (necessary (by positivity) hw ord).2)

theorem score_mul (k d : ℕ) : score k d = k * score 1 d := by
  simp only [score,Nat.cast_one,one_mul,mul_div_assoc]

theorem fixed_odd (ha : 0 < a) (hb : 0 < b)
    (hd : IsPrimePow d) (odd : ¬2 ∣ d) (skip : ¬d ∣ a*b^j)
    (away : ¬d.minFac ∣ b) : score 1 d ≤ rho a b := by
  have hp := Nat.minFac_prime hd.ne_one
  have h : 2 < d.minFac := lt_of_le_of_ne hp.two_le (fun e => odd (e.symm ▸ Nat.minFac_dvd d))
  have small : ¬d ∣ a := fun e => skip (dvd_mul_of_dvd_left e _)
  have e : missing a d.minFac ∣ d := by
    have ne : a.factorization d.minFac < d.factorization d.minFac := by
      by_contra! h
      have hh := (hp.pow_dvd_iff_le_factorization ha.ne').mpr h
      exact small (hd.minFac_pow_factorization_eq ▸ hh)
    exact (pow_dvd_pow _ ne).trans hd.minFac_pow_factorization_eq.dvd
  refine le_trans ?_ ((fixed_max a hb).2 (show Real.log d.minFac / (missing a d.minFac).totient
    ∈ progressionRates a b from ⟨_,hp,h,away,rfl⟩))
  rw [score,Nat.cast_one,one_mul]
  have pos := Nat.totient_pos.mpr (missing_pp a hp).pos
  have ge := Nat.le_of_dvd (Nat.totient_pos.mpr hd.pos) (Nat.totient_dvd_of_dvd e)
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    (by positivity) (by exact_mod_cast ge)

theorem common_small (a b : ℕ) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ d : ℕ, IsPrimePow d → d.minFac ∣ b →
      ¬d ∣ a*b^j → score 1 d < ε := by
  have hi : ∀ᶠ j : ℕ in atTop, ∀ d ∈ powers 1 ε, d.factorization d.minFac ≤ j :=
    (powers 1 ε).eventually_all.mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [hi] with j gj d hd lock no
  by_contra! large
  have le := gj d ((mem_powers pe).mpr ⟨hd,large⟩)
  apply no
  apply dvd_mul_of_dvd_right
  exact hd.minFac_pow_factorization_eq.symm.dvd.trans
    ((pow_dvd_pow_of_dvd lock _).trans (pow_dvd_pow b le))

theorem spend_size (u : ℕ) : spend u ≤ u^2 := by
  have c := card_le_card (filter_subset (fun g => IsPrimePow (2*g)) (Icc 1 u))
  rw [Nat.card_Icc] at c
  have cu : (dyads u).card ≤ u := by unfold dyads; omega
  calc
    _ ≤ ∑ _ ∈ dyads u, u := sum_le_sum fun g _ => Nat.mul_div_le _ _
    _ = (dyads u).card * u := by simp
    _ ≤ u^2 := by rw [sq]; gcongr

end Spec

end
end LocalXII
