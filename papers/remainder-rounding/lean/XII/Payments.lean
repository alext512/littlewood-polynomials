import XII.Thin

/-! Explicit order-Q log price and the uniform little-o estimate (4) for high listed powers. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- Formula (3), on F, including k at one. -/
def payment (n k d : ℕ) := key (copies n k) (4*k) d

variable {P Q n k d L r : ℕ} {a A ε : ℝ} {m : ℕ → ℕ}

theorem payment_pos (n k d : ℕ) : 0 < payment n k d := key_pos _ _ _

theorem Family.level_small (h : Family P Q) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, a * level (demand Q r) ≤ ε*r := by
  filter_upwards [eventually_ge_atTop (3*Q.totient),eventually_log_small (4*|a|) he 1]
    with r hr hs
  have hp := h.phi_two
  have hk := (pow_pos (by omega : 0 < r) 3).trans_le (h.k_lower r)
  rw [pow_one] at hs
  exact (mul_le_mul (le_abs_self a) (h.level_le hr) (level_pos hk).le
    (abs_nonneg _)).trans (by linarith only [hs])

theorem Family.linear_small (h : Family P Q) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, a*r ≤ ε*Real.log (sites P Q r) := by
  filter_upwards [eventual_linear a (half_pos he)] with r hr
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r)])
    (mul_le_mul_of_nonneg_left (h.quadratic r) he.le)

theorem Family.level_height (h : Family P Q) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, a * level (demand Q r) ≤ ε * Real.log (sites P Q r) := by
  filter_upwards [h.level_small a zero_lt_one,h.linear_small 1 he] with r ha hb
  exact ha.trans hb

theorem Range.pay_small (h : Range n k) (ha : Cheb A) (hd : IsPrimePow d)
    (hu : 0 < copies n k d) (hb : depth n k d ≤ 1) :
    Real.log (payment n k d) ≤ score k d + (32+16*A)*level k := by
  have hp := ha.pos
  have hl : Real.log d ≤ level k := Real.log_le_log (by exact_mod_cast hd.pos)
    (by exact_mod_cast cutoff_power h.pos hd (pure_pass hd hu))
  have hs : 0 ≤ 8+8*A+2*Real.log d := by linarith [Real.log_natCast_nonneg d]
  have hx := mul_le_of_le_one_right hs hb
  have he := level_half h.pos
  have ht := mul_le_mul_of_nonneg_left he hp.le
  unfold payment
  linarith only [h.pay_F (4*k) hd.pos,h.total_pp ha hd,hl,hx,he,ht]

theorem Family.pay_high (h : Family P Q) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ d : ℕ, horizon r < d →
      0 < copies (sites P Q r) (demand Q r) d →
      Real.log (payment (sites P Q r) (demand Q r) d) ≤ ε * Real.log (sites P Q r) := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,h.thin,h.high_small (half_pos he),h.high_small zero_lt_one,
    h.level_height (32+16*A) (half_pos he)] with r hm ht hs hu hl
  intro d hd hc
  have hp := (ht.high d hd hc).1
  have hv := hs d hp hd hc
  rw [depth,div_lt_iff₀ hm.1.log_pos] at hv
  linarith only [hv,hl,hm.1.pay_small hA hp hc (hu d hp hd hc).le]

def priceSlope (A : ℝ) (Q : ℕ) := 40+20*A+10*Real.log Q

theorem Family.pay_Q (h : Family P Q) (ha : Cheb A) :
    ∀ᶠ r : ℕ in atTop, ∀ m : ℕ → ℕ, (∀ d, m d ≤ copies (sites P Q r) (demand Q r) d) →
      Real.log (key m (4*demand Q r) Q) ≤ score (demand Q r) Q + priceSlope A Q * r := by
  filter_upwards [h.mild ha,h.depth_Q,h.level_small 1 zero_lt_one,eventually_ge_atTop 1]
    with r hm hq hl hr
  intro m hd
  have he := hm.1.pay (fun d => (hd d).trans (copies_le_raised _ _ _))
    (4*demand Q r) h.right.pos
  have hp := ha.pos
  have hu : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 0 ≤ 8+8*A+2*Real.log Q := by linarith [Real.log_natCast_nonneg Q]
  unfold priceSlope
  linarith only [he,hm.1.total_pp ha h.right,hl,hu,mul_le_mul_of_nonneg_left hq.2 hs,
    mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hu (Real.log_natCast_nonneg Q),
    hp,Real.log_natCast_nonneg Q]

end
end XII
