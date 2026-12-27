import XII.JetData

/-! Part B (6) with one explicit constant for both Taylor degrees and all retained multiplicity profiles. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z D : ℕ} {m : ℕ → ℕ} {H G V U : ℤ[X]} {z : ℂ} {τ A ε : ℝ}

def jetSlope (A : ℝ) (Q : ℕ) :=
  priceSlope A Q + Real.log (derivativeCap Q) +
    Real.log (((2:ℝ)^Q)^Q) + Real.log 8 + 3*Real.log Q

theorem jet_bills (hq : 0 < Q) (hr : 0 < r)
    (hk : Real.log (key m D Q) ≤ score k Q + priceSlope A Q * r) :
    2 * firstBill D m Q r ≤ Real.exp (score k Q + jetSlope A Q * r) ∧
    2 * nextBill D m Q r ≤ Real.exp (score k Q + jetSlope A Q * r) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp := key_pos m D Q
  have hc := derivativeCap_ge Q
  have hc' : 0 < derivativeCap Q := zero_lt_one.trans_le hc
  have hl := Real.log_nonneg hc
  have hq' := Real.log_natCast_nonneg Q
  have h2 := Real.log_nonneg (one_le_pow₀ (n:=Q) (one_le_pow₀ (n:=Q)
    (by norm_num : (1:ℝ) ≤ 2)))
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 8)
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  unfold firstBill nextBill billJet jetSlope
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    linarith only [hk,h3,mul_le_mul_of_nonneg_right hr' h2,mul_le_mul_of_nonneg_right hr' h4,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hq']
  rw [show (2:ℝ)*(4*(↑(Q^(r+1)*key m D Q:ℕ):ℝ)*Q) =
      8 * (((Q:ℝ)^(r+1)*key m D Q)*Q) by push_cast; ring]
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_succ,Real.log_exp]
  linarith only [hk,mul_le_mul_of_nonneg_right hr' h4,mul_le_mul_of_nonneg_right hr' hq',
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) h2]

def JetControl (Q n k r : ℕ) (A : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, (∀ d, m d ≤ copies n k d) →
    2 * firstBill (4*k) m Q r ≤ Real.exp (score k Q + jetSlope A Q * r) ∧
    2 * nextBill (4*k) m Q r ≤ Real.exp (score k Q + jetSlope A Q * r)

theorem Family.jet_control (h : Family P Q) (ha : Cheb A) :
    ∀ᶠ r : ℕ in atTop, JetControl Q (sites P Q r) (demand Q r) r A := by
  filter_upwards [h.pay_Q ha,eventually_gt_atTop 0] with r hp hr
  exact fun m hm => jet_bills h.right.pos hr (hp m hm)

theorem Changed.taylor_price (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) (hc : JetControl Q n k r A) (hz : IsPrimitiveRoot z Q) :
    ‖aeval z (hasseDeriv r H)‖ ≤ Real.exp (score k Q + jetSlope A Q * r) ∧
    ‖aeval z (hasseDeriv (r+1) H)‖ ≤ Real.exp (score k Q + jetSlope A Q * r) := by
  have he := c.jet_bounds h hd g hz
  have hx := hc m hd.le
  exact ⟨he.1.trans hx.1,he.2.trans hx.2⟩

end
end XII
