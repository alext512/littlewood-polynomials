import XII.Allowance

/-! Uniform passage from the actual order window to all finite guards. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {A : ℝ}

theorem order_power (A : ℝ) : 173 ≤ allowancePower A := by
  unfold allowancePower
  omega

theorem Range.sampling (h : Range n k) : 18*lengthD n k^7 ≤ (2*k)^173 := by
  have ht : 2 ≤ 2*k := by have := h.pos; omega
  have hx : 18 ≤ (2*k)^5 := (by decide : 18 ≤ 2^5).trans (Nat.pow_le_pow_left ht _)
  have he := Nat.mul_le_mul hx (Nat.pow_le_pow_left h.D_le 7)
  rwa [← pow_mul,← pow_add] at he

theorem Range.span_bound (h : Range n k) : 4*spanCost n k ≤ (2*k)^173 := by
  have hk := h.pos
  have hh : k^2 ≤ k^7 := Nat.pow_le_pow_right hk (by decide)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < 2*k) (by decide : 7 ≤ 173))
  rw [mul_pow]
  have := h.span_le
  norm_num
  omega

theorem Mild.guards (h : Mild n k A) (he : Even n) (hu : numerator A n k ≤ n) :
    Guards n k := by
  have hk : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by have := h.pos; omega)
  have hl : (2*(k:ℝ))^173 ≤ (n:ℝ) :=
    (pow_le_pow_right₀ hk (order_power A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.h_one)).trans hu)
  have hnn : (2*k)^173 ≤ n := by exact_mod_cast hl
  exact ⟨h.toRange,he,h.sampling.trans hnn,
    h.margin_bound.trans ((div_le_one (by exact_mod_cast h.npos)).mpr hu),
    h.span_bound.trans hnn,h.step⟩

/-- Part A (9), with the constant outside all k,n quantifiers. -/
def InWindow (C : ℝ) (n k : ℕ) :=
  (k:ℝ)*Real.log (2*Real.log n) ≤ C*(Real.log n)^2

theorem log_power_small (A : ℝ) (e : ℕ) :
    ∀ᶠ x : ℝ in atTop, A * (Real.log x)^e ≤ x := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero e).comp
    Real.tendsto_log_atTop).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0:ℝ)] with x he hx
  simp only [Function.comp_apply,Real.exp_neg,Real.exp_log hx,← mul_assoc,← div_eq_mul_inv,← mul_div_assoc] at he
  exact ((div_lt_one hx).mp he).le

theorem logN_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loose_space (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 8*A + 32*(3*Real.log x)^2 + 8 + 3*Real.log x ≤ x := by
  filter_upwards [log_power_small 1000 2,eventually_ge_atTop (16*A+16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x h₁ h₂ h₃
  nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 1 by norm_num) h₃]

theorem window_ratio {C : ℝ} (hc : 0 < C) (_ha : Cheb A) (hh : 2 ≤ Real.log n)
    (hu : C*(100+8*A) ≤ Real.log (Real.log n)) (hw : InWindow C n k) :
    (100+8*A)*k ≤ (Real.log n)^2 := by
  have he : Real.log (Real.log n) ≤ Real.log (2*Real.log n) :=
    Real.log_le_log (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ hc
  unfold InWindow at hw
  linarith [mul_le_mul_of_nonneg_right (hu.trans he) (Nat.cast_nonneg (α:=ℝ) k)]

theorem window_sufficient {C : ℝ} (hc : 0 < C) (ha : Cheb A) (_hn : 0 < n)
    (hk : 0 < k) (hh : 2 ≤ Real.log n)
    (hu : C*(100+8*A) ≤ Real.log (Real.log n))
    (hv : 8*A + 32*(3*Real.log (Real.log n))^2 + 8 + 3*Real.log (Real.log n) ≤ Real.log n)
    (he : (Real.log n)^(3*allowancePower A+3) ≤ n) (hw : InWindow C n k) :
    Mild n k A ∧ numerator A n k ≤ n := by
  have hr := window_ratio hc ha hh hu hw
  have hp := ha.pos
  have hh' : 0 < Real.log n := by linarith
  have h1 : (k:ℝ) ≤ (Real.log n)^2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) k,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) k)]
  have h2 : 2*(k:ℝ) ≤ (Real.log n)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.log n))]
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have h3 : numerator A n k ≤ n := by
    rw [pow_add,pow_mul] at he
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 (allowancePower A))
      (by positivity)).trans he
  have h4 : (2*(k:ℝ))^4 ≤ (n:ℝ) :=
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2*k by omega))
      ((by decide : 4 ≤ 173).trans (order_power A))).trans
      ((le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith : 1 ≤ Real.log n))).trans h3)
  refine ⟨⟨⟨hk,by exact_mod_cast h4⟩,ha,?_,?_⟩,h3⟩
  · rw [ratioK,← mul_div_assoc,div_le_iff₀ hh']
    rwa [sq] at hr
  have hll : level k ≤ 3 * Real.log (Real.log n) := hl
  linarith [pow_le_pow_left₀ (level_pos hk).le hll 2]

theorem uniform_window {C : ℝ} (hc : 0 < C) (ha : Cheb A) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → InWindow C n k →
      Mild n k A ∧ numerator A n k ≤ n ∧ (Even n → Guards n k) := by
  filter_upwards [eventually_gt_atTop 0,logN_top.eventually (eventually_ge_atTop 2),
    logN_top.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (C*(100+8*A)))),logN_top.eventually (loose_space A),
    tendsto_natCast_atTop_atTop.eventually (log_power_small 1 (3*allowancePower A+3))]
    with n hn hh hu hv he
  intro k hk hw
  rw [one_mul] at he
  obtain ⟨hm,hb⟩ := window_sufficient hc ha hn hk hh hu hv he hw
  exact ⟨hm,hb,fun h => hm.guards h hb⟩

/-- Uniform in every positive k satisfying (9), including sequences with bounded k. -/
theorem uniform_guards {C : ℝ} (hc : 0 < C) (ha : Cheb A) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → Even n → InWindow C n k →
      Guards n k ∧ slack n k ≤ (2*(k:ℝ))^allowancePower A * (Real.log n)^3 / n := by
  filter_upwards [uniform_window hc ha] with n hn
  intro k hk he hw
  obtain ⟨hm,_,hg⟩ := hn k hk hw
  exact ⟨hg he,hm.margin_bound⟩

end
end XII
