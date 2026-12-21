import Arithmetic.MomentData

/-! Quantitative contraction in the exact quotient after a centered
translation. No parity or reflection property is needed until one
asks for an arithmetic class. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k n N b : ℕ} {s : Finset ℕ} {G : ℤ[X]} {u : ℕ → ℝ}

def loss (m N b : ℕ) : ℝ := b / ((N:ℝ) * (m:ℝ)^80)

theorem InBlock.log_upper (hn : InBlock m N) : Real.log N ≤ 1 + (m:ℝ) := by
  have hb : (0:ℝ) < block m := by exact_mod_cast block_pos m
  have hu : (N:ℝ) ≤ 2*(block m:ℝ) := by exact_mod_cast hn.2.le
  refine (Real.log_le_log (by exact_mod_cast hn.pos) hu).trans ?_
  rw [Real.log_mul (by norm_num) hb.ne']
  exact add_le_add (by linarith [Real.log_two_lt_d9]) (scale_le m)

theorem space_for_interval (hm : 64 ≤ m) (hb : m^100 ≤ b) : spacious b (m^14) := by
  have hh : 1024 ≤ m^2 := (by norm_num : 1024 ≤ 64^2).trans (Nat.pow_le_pow_left hm _)
  exact (Nat.mul_le_mul_right ((m^14)^7) hh).trans (by ring_nf; exact hb)

theorem edge_cost (hm : 64 ≤ m) (hn : InBlock m N) :
    1 + (↑(m^14:ℕ) * condition (m^14)) * (1 + Real.log N) ≤ (m:ℝ)^80 := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 1 + Real.log N ≤ 3 * (m:ℝ) := by linarith [hn.log_upper]
  have hh : (1:ℝ) ≤ (m:ℝ)^71 := one_le_pow₀ (by linarith)
  have hc : (12289:ℝ) ≤ (m:ℝ)^9 := by
    exact (by norm_num : (12289:ℝ) ≤ 64^9).trans (pow_le_pow_left₀ (by norm_num) hm' _)
  unfold condition
  push_cast
  refine (add_le_add hh (mul_le_mul_of_nonneg_left ha (by positivity :
    0 ≤ (m:ℝ)^14 * (4096 * ((m:ℝ)^14)^4)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (m:ℝ)^71)]

theorem Roster.contract (hs : Roster m k s) (hn : InBlock m (n+2*b))
    (hb : m^100 ≤ b) (hu : ∀ j < n, |u j| ≤ 1)
    (hw : Realizes n (orderPoly m k) (listPoly s) G u) :
    ∃ v, (∀ j < n+2*b, |v j| ≤ 1-loss m (n+2*b) b) ∧
      Realizes (n+2*b) (orderPoly m k) (listPoly s) (X^b*G) v := by
  have hm := hs.room.1
  have hm0 : 0 < m := by omega
  have hb0 := (pow_pos hm0 _).trans_le hb
  have hK : 0 < (↑(m^14:ℕ) * condition (m^14)) := by unfold condition; positivity
  have he := (family_spectrum hs.room hs.bound hs.sub).edgeEstimate
    (space_for_interval hm hb) (show b ≤ Margin.width n b by unfold Margin.width; omega)
  have ha : 1 ≤ (m:ℝ)^80 := one_le_pow₀ (by exact_mod_cast hm0)
  have hc := sub_nonneg.mpr (div_le_self (Margin.rho_pos (Margin.width_pos n hb0) hb0).le ha
    |>.trans (Margin.rho_le n hb0))
  obtain ⟨v,hv,hd⟩ := Margin.Readback.contracted (family_closed _ _ _) hb0 hu (hs.low hw) hK
    he (edge_cost hm hn) (Dual.raw _ _ _ hc)
  exact ⟨v,hv,hs.shift hw hd⟩

end
end Arithmetic
