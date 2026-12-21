import Arithmetic.ConditionVariation

/-! A finite continuous criterion for the pair transfer. The two
conditional tests can use arbitrary compatible sublists. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Polynomial
noncomputable section

def ProductRestored (m n k : ℕ) (s : Finset ℕ) (r : Bool) (δ : ℝ) :=
  ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ)

structure Instance (m n k J : ℕ) (s t : Finset ℕ) (r : Bool) (G : ℤ[X]) (F : Profile)
    (ρ δ d : ℝ) : Prop where
  regular : Regular m
  large : 32768 ≤ m
  length : InBlock m n
  many : m^36 ≤ n
  full : Roster m k s
  short : Roster m k t
  cut : Cut s t J
  fits : J ≤ n
  pos : 0 < ρ
  radius : ρ ≤ 1
  bounded : RegularProfile J F (1-ρ)
  classData : Admissible n r (orderPoly m k) (listPoly t) G
  approx : Approximation m n k J t G F (J*quadCost k/n)
  spareRoom : headroom m n J δ ρ d

variable {m n J k p L M : ℕ} {s t l q : Finset ℕ} {r : Bool} {G : ℤ[X]} {F : Profile}
    {ρ δ d E U V : ℝ}

theorem Instance.unit (h : Instance m n k J s t r G F ρ δ d) : RegularProfile J F 1 :=
  h.bounded.mono (sub_le_self _ h.pos.le)

theorem Instance.direct (h : Instance m n k J s t r G F ρ δ d)
    (he : Affordable k n s t E) (hb : 2*allowance m E ≤ ρ) : ProductRestored m n k s r δ := by
  have := quad_nonneg k
  exact restore_bound h.regular h.large h.length h.many h.full h.cut h.bounded.pos le_rfl h.fits
    h.pos h.radius h.bounded.bound h.classData h.approx (by positivity)
    (le_add_of_nonneg_right (by positivity)) he (hb.trans (slack_lower h.bounded.pos h.bounded.bound))
    h.spareRoom

theorem Instance.projection (h : Instance m n k J s t r G F ρ δ d)
    (hc : Cut s l L) (hl : L ∣ J) (ht : l ⊆ t) (hu : Affordable k n s l U)
    (hb : 2*allowance m U ≤ slack L (condition J L F)) : ProductRestored m n k s r δ := by
  have hp := Nat.pos_of_dvd_of_pos hl h.bounded.pos
  have := quad_nonneg k
  exact restore_bound h.regular h.large h.length h.many h.full hc hp
    (Nat.le_of_dvd h.bounded.pos hl) h.fits h.pos h.radius (h.bounded.conditioned hp).bound
    (h.classData.restrict ht) (h.approx.conditioned h.bounded hl ht hc.keep)
    (by positivity) (le_add_of_nonneg_right (by positivity)) hu hb h.spareRoom

theorem Instance.smoothed (h : Instance m n k J s t r G F ρ δ d)
    (hm : CostBound m) (hd : 0 < d) (hd' : d < 1/2) (he : Affordable k n s t E)
    (hb : 2*allowance m E ≤ slack J (ContinuousTime.smoothed d F)) : ProductRestored m n k s r δ := by
  have := quad_nonneg k
  exact restore_bound h.regular h.large h.length h.many h.full h.cut h.bounded.pos le_rfl h.fits
    h.pos h.radius (h.bounded.smoothed_bound hd).bound h.classData
    (h.approx.smooth hm h.short h.unit hd hd') (by positivity) le_rfl he hb h.spareRoom

structure Limits (m n k J L p : ℕ) (d E U V : ℝ) : Prop where
  cost : CostBound m
  positive : 0 < d
  small : d < 1/2
  grid : gridCost m J n ≤ sizeAt m (ratio m k p - 1) / 4
  step : d ≤ sizeAt m (ratio m k p - 1)/32
  tail : 2*allowance m U ≤ sizeAt m (ratio m k p - 1)/256
  pair : (L:ℝ)*p*(4*(2*allowance m V)) ≤ 1/2
  smooth : 2*allowance m E ≤ d/(8*(L:ℝ))

theorem Instance.pair (h : Instance m n k J s t r G F ρ δ d)
    (hc : Cut s l L) (hl : L ∣ J) (ht : l ⊆ t) (hQ : Cut s q M) (hM : M ∣ J) (hq : q ⊆ t)
    (hpL : p ∣ L) (hpM : ¬p ∣ M) (hp : Lone p t) (hpn : ¬p ∣ n)
    (he : Affordable k n s t E) (hu : Affordable k n s l U) (hv : Affordable k n s q V)
    (hb : Limits m n k J L p d E U V) : ProductRestored m n k s r δ := by
  by_cases h₁ : 2*allowance m U ≤ slack L (condition J L F)
  · exact h.projection hc hl ht hu h₁
  by_cases h₂ : 2*allowance m V ≤ slack M (condition J M F)
  · exact h.projection hQ hM hq hv h₂
  apply h.smoothed hb.cost hb.positive hb.small he
  refine hb.smooth.trans (variation_slack h.unit hl hM hpL hpM hp h.short h.length hpn
    h.classData.1 h.approx ((grid_bound h.full h.large n J).trans hb.grid)
    hb.positive hb.small hb.step ((lt_of_not_ge h₁).trans_le hb.tail) ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (by norm_num))
    (by positivity)).trans hb.pair

theorem make_instance (hm : Regular m) (hm' : 32768 ≤ m) (hn : InBlock m n) (hn' : m^36 ≤ n)
    (hs : Roster m k s) (ht : Roster m k t) (hc : Cut s t J) (hp : 0 < J) (hJ : J ≤ n)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hf : Feasible n r (orderPoly m k) (listPoly t) G (1-ρ))
    (hb : headroom m n J δ ρ d) : ∃ F, Instance m n k J s t r G F ρ δ d := by
  obtain ⟨ha,u,hu,hw⟩ := hf
  refine ⟨cycle J (toProduct n J u),hm,hm',hn,hn',hs,ht,hc,hJ,hr,hr',
    cycle_regular hp (toProduct_bounded hp hJ hu),ha,?_,hb⟩
  intro z i hi
  rw [cycle_same]
  exact initial ht hp hJ hc.keep hw (fun j hj => (hu j hj).trans (sub_le_self _ hr.le)) z i hi

end
end Arithmetic.ContinuousTime
