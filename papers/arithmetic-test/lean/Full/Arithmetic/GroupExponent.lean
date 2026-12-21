import Arithmetic.Extraction

/-! Equations (67) and (68) as implications for every lower exponent
of a sequence of groups. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

def factorExponent (x b v : ℝ) := x + (x/b - x/v)

variable {a b c v x η θ : ℝ} {M K P : ℕ → ℕ} {R : ℕ → Bool}

theorem GapGroup.factor_limit (g : GapGroup M K P R v b c) (h : Regime M K x)
    (hb : 0 < b) (hv : v ≤ 1) :
    Tendsto (fun i => Real.log (groupFactor (M i) (K i) (P i) v)/scale (M i)) atTop
      (𝓝 (factorExponent x b v)) := by
  have he := le_of_tendsto g.limit g.upper
  apply product_limit _ (h.common_limit g.limit hb (hb.trans_le he) hv g.upper)
  filter_upwards [h.large,h.orders] with i hm hk
  exact common_prime hm hk.2 _ _

theorem GapGroup.lower (g : GapGroup M K P R v b c) (h : Regime M K x)
    (hb : 0 < b) (hv : v ≤ 1) :
    Above M (fun i => (groupFactor (M i) (K i) (P i) v:ℝ) *
      (groupGaps (M i) (K i) (R i) (P i) v).card) (factorExponent x b v+c) := by
  refine (above_log h.blocks ?_ (g.factor_limit h hb hv)).mul g.many
  filter_upwards [h.large,h.orders] with i hm hk
  exact_mod_cast groupFactor_pos hm hk.2 (P i) v

theorem GapGroup.trivial (g : GapGroup M K P R v b c) (h : Regime M K x)
    (hb : 0 < b) (hv : v ≤ 1) : factorExponent x b v + c ≤ 1 := by
  refine (g.lower h hb hv).compare ((growth_block M).const_mul h.blocks
    (by norm_num : (0:ℝ) ≤ 2)) h.blocks ?_
  filter_upwards [h.large,h.orders] with i hm hk
  exact group_trivial hm hk.2 _ _ _

theorem GapGroup.spacing (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hη : 0 < η) (hη' : η < 1-x) (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1) :
    factorExponent x b (1-η) + c ≤ θ := by
  have hbv := le_of_tendsto g.limit g.upper
  have ha' : a < 1 := by linarith
  have hg := h.group_transfer hη hη' g.limit g.upper ha hab hlt ht
  have hj := (h.stride_growth ha ha').enlarge (max_lt_iff.mp hlt).1.le
  have hf := (hj.add (growth_size M θ) h.blocks).const_mul h.blocks (by norm_num : (0:ℝ) ≤ 2)
  refine (g.lower h (by linarith) (by linarith)).compare hf h.blocks ?_
  filter_upwards [h.large,h.orders,(eps_zero.comp h.blocks).eventually_lt_const ha,
    g.limit.eventually_const_lt (show a < b by linarith),hg] with i hm hk h0 hp he
  exact group_count hm hk.1 hk.2 h0.le ha'.le hp.le (R i) he

end
end Arithmetic
