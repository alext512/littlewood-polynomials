import Arithmetic.Rates

/-! A common quantitative budget. All sites and spacings throughout
the dyadic block use the same inequalities. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

structure BaseBudget (m J : ℕ) (θ : ℝ) : Prop where
  site : m^100 ≤ block m
  space : (m:ℝ)^100 ≤ sizeAt m θ
  cols : J ≤ block m
  margin : Arithmetic.margin m (eps m) ≤ 1
  cost : 8*(m:ℝ)^80*(Arithmetic.margin m (eps m)*block m + (m:ℝ)^290*J) ≤ sizeAt m θ

variable {m J n T h : ℕ} {a b θ x : ℝ} {M K : ℕ → ℕ}

theorem Regime.base_budget (h : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, BaseBudget (M i) (stride (M i) (K i) a) θ := by
  have hx0 := div_nonneg h.nonneg ha.le
  have ht0 := hx0.trans_lt hx
  have hj := h.stride_growth ha ha'
  have hm := growth_margin h.blocks
  have hmb := hm.mul (growth_block M)
  rw [neg_add_cancel] at hmb
  have hs := (hmb.enlarge hx0).add (hj.polynomial h.blocks 290) h.blocks
  have hh := (hs.polynomial h.blocks 80).const_mul h.blocks (by norm_num : (0:ℝ) ≤ 8)
  filter_upwards [h.blocks.eventually (poly_le_block 100),
    (growth_poly h.blocks 100).bound _ ht0,hj.le (above_block M) (hx.trans ht),
    hm.bound 0 (by norm_num),hh.bound _ hx] with i hi h1 h2 h3 h4
  rw [sizeAt_zero] at h3
  rw [← mul_assoc] at h4
  exact ⟨hi,h1,by exact_mod_cast h2,h3,h4⟩

theorem Grid.half (hg : Grid n T J) : (n:ℝ) ≤ 2*((T:ℝ)*J) := by
  have h₁ := hg.lt
  have h₂ : J ≤ T*J := Nat.le_mul_of_pos_left J hg.rows
  exact_mod_cast (show n ≤ 2*(T*J) by omega)

theorem loss_bounds (hm : 0 < m) (hh : h ≤ n) : 0 ≤ loss m n h ∧ loss m n h ≤ 1 := by
  have h1 : (1:ℝ) ≤ (m:ℝ)^80 := one_le_pow₀ (by exact_mod_cast hm)
  rw [loss]
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact (by exact_mod_cast hh : (h:ℝ) ≤ n).trans (le_mul_of_one_le_right (by positivity) h1)

theorem loss_mul (hm : 0 < m) (hn : 0 < n) (h : ℕ) :
    loss m n h * n = (h:ℝ) / (m:ℝ)^80 := by
  rw [loss,div_mul_eq_mul_div]
  field_simp
  ring

theorem BaseBudget.step (hb : BaseBudget m J θ) (hh : sizeAt m θ ≤ h) :
    m^100 ≤ h := by exact_mod_cast hb.space.trans hh

theorem BaseBudget.cost_bound (hb : BaseBudget m J θ) (hm : 0 < m)
    (hn : InBlock m n) (hh : sizeAt m θ ≤ h) :
    Arithmetic.margin m (eps m)*n + 2*(m:ℝ)^290*J ≤ loss m n h*n/4 := by
  have hp := margin_pos m (eps m)
  have he := mul_le_mul_of_nonneg_left (by exact_mod_cast hn.2.le :
    (n:ℝ) ≤ 2 * block m) hp.le
  have ht := hb.cost.trans hh
  rw [loss_mul hm hn.pos,div_div,le_div_iff₀ (by positivity)]
  linarith only [ht,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (m:ℝ)^80)]

theorem Grid.direct_slack (hg : Grid n T J) (hm : 0 < m) (hn : 0 < n)
    (hh : sizeAt m θ ≤ h) (he : 2*(m:ℝ)^80*reserve m (sizeAt m a) ≤ sizeAt m θ) :
    reserve m (sizeAt m a) ≤ (T:ℝ)*J*loss m n h := by
  have h0 : 0 ≤ loss m n h := by unfold loss; positivity
  have ht := mul_le_mul_of_nonneg_right hg.half h0
  rw [mul_comm (n:ℝ),loss_mul hm hn] at ht
  have hs : 2*reserve m (sizeAt m a) ≤ (h:ℝ)/(m:ℝ)^80 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [he.trans hh]
  linarith only [ht,hs]

end
end Arithmetic
