import XII.BinaryEnd

/-! Tight dyadic scale in each case, simplicity, and a polynomial price for the selected period. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d L r Z z : ℕ} {a A ε γ : ℝ}

theorem Edge.pair (h : Edge P n k Z) (hp : IsPrimePow P) (he : P.minFac ≠ 2) :
    Pair P Z := ⟨hp,h.dyad.pp,by rwa [h.dyad.base]⟩

theorem Edge.pure (h : Edge P n k Z) (he : P.minFac = 2) :
    level k ≤ score k Z ∧ score k Z < 2 * level k := by
  have hc := h.hit
  have hd := h.last
  rw [edgePrice,if_pos he] at hd hc
  rw [score_eq] at hd
  refine ⟨hc,?_⟩
  rw [score_eq,h.dyad.rate_double]
  linarith

theorem Edge.simple (h : Edge P n k Z) (hp : IsPrimePow P) (hr : Range n k) :
    copies n k (reservedTime P Z) = 1 := by
  unfold reservedTime
  split_ifs with he
  · have hh := h.pure he
    have hb : b n k Z = 0 := by
      apply Nat.eq_zero_of_not_pos
      rw [b_pos hr.pos hr.order.le]
      linarith [hr.large,hh.2,level_pos hr.pos]
    rw [copies_pp h.dyad.pp,pureCount,if_pos hh.1,if_pos hb]
  exact (h.pair hp he).active (by simpa only [edgePrice,if_neg he] using h.hit)

theorem Edge.odd_price (h : Edge P n k Z) (hp : IsPrimePow P) (hr : Range n k)
    (he : P.minFac ≠ 2) : mix n k P Z ≤ 12 * level k := by
  have hu : (b n k Z:ℝ) ≤ 4*((b n k (2*Z):ℝ)+1) := by
    refine (hr.b_depth h.dyad.pp).trans ?_
    have ht := hr.depth_b h.dyad.double.pp
    rw [depth_eq] at ht
    rw [depth_eq,h.dyad.rate_double]
    linarith
  have hh := h.last
  rw [edgePrice,if_neg he,mix] at hh
  rw [mix,h.dyad.rate_double]
  linarith only [hh,mul_le_mul_of_nonneg_right hu (rate_pos hp).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b n k P)) (rate_pos h.dyad.double.pp).le,
    level_half hr.pos,rate_short hp]

theorem Edge.pos (h : Edge P n k Z) (hp : IsPrimePow P) : 0 < reservedTime P Z := by
  unfold reservedTime
  split
  · exact h.dyad.pp.pos
  exact Nat.mul_pos hp.pos h.dyad.pp.pos

theorem Edge.idx (h : Edge P n k Z) (hp : IsPrimePow P) (hr : Range n k) :
    reservedTime P Z ∈ Icc 1 (4*k) :=
  hr.active_index (h.pos hp) (by rw [h.simple hp hr]; decide)

theorem Edge.reserve_order (h : Edge P n k Z) (hp : IsPrimePow P) (ht : Thin n k L) :
    initialOrder P Q L (reservedTime P Z) := by
  rw [reservedTime]
  split_ifs with he
  · exact Or.inr ⟨h.dyad.pp,Or.inl h.dyad.base⟩
  exact Or.inl (ht.mixed _ ((h.pair hp he).mixed_iff.mpr (by
    simpa only [edgePrice,if_neg he] using h.hit))).le

theorem Edge.pay (h : Edge P n k Z) (hp : IsPrimePow P) (hr : Range n k) (ha : Cheb A) :
    Real.log (payment n k (reservedTime P Z)) ≤ (40+16*A)*level k := by
  have h1 := ha.pos
  have h2 := level_pos hr.pos
  have ht := h.simple hp hr
  have hi := h.idx hp hr
  rw [reservedTime] at ht hi ⊢
  split_ifs at ht hi ⊢ with he
  · have hh := h.pure he
    have hb : depth n k Z ≤ 1 := by
      rw [depth,div_le_iff₀ hr.log_pos]
      linarith [hr.large]
    have hc := hr.pay_small ha h.dyad.pp (by rw [ht]; decide) hb
    linarith
  have hl := (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hi).1 :
    (0:ℝ) < (↑(P*Z:ℕ):ℝ)) (by exact_mod_cast (mem_Icc.mp hi).2)).trans (log_four hr.pos)
  unfold payment
  linarith only [hr.pay_F (4*k) (mem_Icc.mp hi).1,hr.total_mix (h.pair hp he),hl,
    h.odd_price hp hr he,mul_pos h1 h2,h2]

theorem Edge.pow_size (h : Edge P n k Z) (he : P.minFac = 2) :
    k * Real.log 2 < Z * level k ∧ Z * level k ≤ 2*k * Real.log 2 := by
  have ht := h.dyad.pp.pos
  obtain ⟨hu,hl⟩ := h.pure he
  constructor
  · linarith only [mul_lt_mul_of_pos_right hl (by exact_mod_cast ht : (0:ℝ) < Z),
      h.dyad.score_id k]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) Z),
    h.dyad.score_id k]

theorem Edge.mixed_size (h : Edge P n k Z) (hp : IsPrimePow P) (hr : Range n k)
    (he : P.minFac ≠ 2) :
    b n k P * Real.log 2 < Z * level k ∧
    Z * level k ≤ 8*ratioK n k*Real.log 2 := by
  have hh := h.hit
  have hl := h.last
  rw [edgePrice,if_neg he] at hh hl
  have hz : (0:ℝ) < Z := by exact_mod_cast h.dyad.pp.pos
  constructor
  · have hu : b n k P * rate (2*Z) < level k :=
      lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by positivity) (rate_pos hp).le)) hl
    have hv := mul_lt_mul_of_pos_right hu hz
    have hw := h.dyad.double.rate_id
    rw [Nat.cast_mul,Nat.cast_ofNat] at hw
    linarith only [hv,congrArg (fun x : ℝ => b n k P * x) hw]
  have hu := hh.trans (hr.mix_ratio (h.pair hp he))
  have hv := mul_le_mul_of_nonneg_right hu hz.le
  rw [mul_assoc (4*depth n k P),h.dyad.rate_id] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right (hr.depth_le hp)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
end XII
