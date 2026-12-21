import Arithmetic.Interval

/-! Equations (35), (37)–(39), (46) and (48) for the actual lists.
All losses use one absolute exponent in M = log X. -/
namespace Arithmetic
open Polynomial Finset Filter
noncomputable section

variable {m n N k b : ℕ} {u h : ℕ → ℝ} {s : Finset ℕ} {G : ℤ[X]} {r : Bool}

theorem scale_double (hm : 4 ≤ m) (d : ℕ) :
    (m:ℝ)^d ≤ (scale m)^(2*d) := by
  have hh : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [scale_half m, sq_nonneg ((m:ℝ)-4)] : (m:ℝ) ≤ scale m^2) _

def marginGain (m N b : ℕ) := (b:ℝ)/((N:ℝ)*scale m^160)

theorem gain_le_loss (hm : 4 ≤ m) (hN : 0 < N) (b : ℕ) :
    marginGain m N b ≤ loss m N b := by
  unfold marginGain loss
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (scale_double hm 80) (by positivity))

theorem Roster.thirty_five (hs : Roster m k s) (hn : InBlock m n)
    (hN : InBlock m (n+2*b)) (hb : period m k s ∣ b) (hh : scale m^200 ≤ b)
    (h : Feasible n r (orderPoly m k) (listPoly s) G 1) :
    Feasible (n+2*b) r (orderPoly m k) (listPoly s) (X^b*G) (1-marginGain m (n+2*b) b) := by
  have := hs.room.1
  have h4 : 4 ≤ m := by omega
  have he : (m:ℝ)^100 ≤ b := (scale_double h4 100).trans hh
  exact (hs.interval hn hN hb (by exact_mod_cast he) h).mono
    (sub_le_sub_left (gain_le_loss h4 hN.pos b) 1)

theorem Roster.forty_eight (hs : Roster m k s)
    (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1) (hw : Realizes n (orderPoly m k) (listPoly s) G u)
    {c : ↥(nodes s) → ℕ → ℂ}
    (hr : Margin.Represents (n+2*b) ((family m k s).rows c) h)
    (hh : Margin.Normalized (n+2*b) h)
    (he : Margin.loss (n+2*b) (Margin.pad n b u) h < Margin.rho (n+2*b) b / 4) :
    let N := n + 2*b
    let ell₀ := Margin.loss N (Margin.pad n b u) h
    let r₀ := Margin.rho N b
    1/2 ≤ 1 - ell₀ - ell₀/r₀ ∧
    1 - ell₀ - ell₀/r₀ ≤ Margin.weighted N (Margin.pad n b u) h ∧
    Margin.weighted N (Margin.pad n b u) h ≤
      (1+Real.log N) * Margin.constants ((family m k s).rows c) := by
  obtain ⟨hl,hm,_⟩ := Margin.eq38 hb hu hh he
  exact ⟨hl,hm,Margin.weighted_upper hb hu (hs.low hw) hr⟩

theorem Roster.thirty_seven (hs : Roster m k s) (hN : InBlock m (n+2*b))
    (hb : scale m^200 ≤ b) (hu : ∀ j < n, |u j| ≤ 1) (hw : Realizes n (orderPoly m k) (listPoly s) G u)
    {c : ↥(nodes s) → ℕ → ℂ}
    (hr : Margin.Represents (n+2*b) ((family m k s).rows c) h)
    (hh : Margin.Normalized (n+2*b) h) :
    Margin.constants ((family m k s).rows c) ≤
      scale m^160 * (Margin.leftMass b h / b) ∧
    Margin.leftMass b h ≤ ↑(n+2*b) * Margin.loss (n+2*b) (Margin.pad n b u) h ∧
    marginGain m (n+2*b) b ≤ Margin.loss (n+2*b) (Margin.pad n b u) h := by
  have hm := hs.room.1
  have h4 : 4 ≤ m := by omega
  have he : (m:ℝ)^100 ≤ b := (scale_double h4 100).trans hb
  have hb' : m^100 ≤ b := by exact_mod_cast he
  have hb0 := (pow_pos (by omega : 0 < m) _).trans_le hb'
  have hK : 0 < (↑(m^14:ℕ) * condition (m^14)) := by unfold condition; positivity
  have ha := (edge_cost hm hN).trans (scale_double h4 80)
  have hc : ↑(m^14:ℕ) * condition (m^14) ≤ scale m^160 := by
    rw [show 2*80 = 160 by decide] at ha
    linarith only [ha,mul_nonneg hK.le (Real.log_natCast_nonneg (n+2*b))]
  have hend := (family_spectrum hs.room hs.bound hs.sub).edgeEstimate
    (space_for_interval hm hb') (show b ≤ n+2*b by omega) c h hr hh
  refine ⟨le_trans hend (mul_le_mul_of_nonneg_right hc (by unfold Margin.leftMass; positivity)),
    Margin.left_budget h hb0 hu,?_⟩
  rw [marginGain,← div_div]
  exact Margin.eq37 hb0 hu (hs.low hw) hr hh hK hend ha

end
end Arithmetic
