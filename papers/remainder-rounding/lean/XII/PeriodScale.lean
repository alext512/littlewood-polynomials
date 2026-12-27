import XII.Tuning

/-! Largest admissible dyad and two-sided scales, including the additive logarithmic constant in §6. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z : ℕ} {γ τ : ℝ}

structure Largest (P Q r n k L t Z : ℕ) (τ : ℝ) : Prop
    extends Tuned P Q r n k L t Z τ where
  greatest : ∀ x, Dyad x → level k ≤ edgePrice n k P x → x ≤ Z
  binary : P.minFac = 2 →
    k * Real.log 2 < Z * level k ∧ Z * level k ≤ 2*k * Real.log 2
  odd_case : P.minFac ≠ 2 →
    rate P/2*r * Real.log 2 < Z * level k ∧
      Z * level k ≤ 24*Q.totient*r*Real.log 2

theorem Family.largest (h : Family P Q) (hg : 0 < γ) :
    ∀ᶠ r : ℕ in atTop, ∃ t Z, Largest P Q r (sites P Q r) (demand Q r) (horizon r) t Z
      (tolerance (sites P Q r) r γ) := by
  filter_upwards [h.balanced,h.has_edge,h.quantized hg,h.deep_left] with r hb he hq hd
  obtain ⟨Z,hz,hh⟩ := he
  have hc : Companion P Q r (sites P Q r) (demand Q r) (horizon r) (reservedTime P Z) :=
    ⟨hb,Z,hz,rfl⟩
  refine ⟨_,Z,⟨hc,hq _ hc,hz,rfl⟩,hh,hz.pow_size,?_⟩
  intro hp
  obtain ⟨hl,hu⟩ := hz.mixed_size h.left hb.toRange hp
  have hx := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact ⟨(mul_le_mul_of_nonneg_right hd hx).trans_lt hl,hu.trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.ratio_upper hb.grid.parameter)
      (by norm_num : (0:ℝ) ≤ 8)) hx).trans_eq (by ring))⟩

theorem Family.proportion_eq (h : Family P Q) :
    proportion P Q = Q.totient * Real.log P.minFac / (P.totient * Real.log Q.minFac) := by
  have hp := Nat.totient_pos.mpr h.left.pos
  have hq := Nat.totient_pos.mpr h.right.pos
  have hl : 0 < Real.log Q.minFac := lt_of_lt_of_le (by norm_num) h.base_log
  rw [proportion,rate,rate]
  field_simp
  ring

theorem Family.log_gap (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, |((r:ℝ)*rate P + b (sites P Q r) (demand Q r) P*rate Q) -
      2*rate P*r| ≤ (1+proportion P Q)*rate Q := by
  filter_upwards [h.balance] with r hb
  have hQ := rate_pos h.right
  have he : proportion P Q*rate Q = rate P := div_mul_cancel₀ _ hQ.ne'
  have hu := mul_le_mul_of_nonneg_right hb.2.1 hQ.le
  rw [← abs_of_pos hQ,← abs_mul,abs_of_pos hQ] at hu
  refine le_trans (le_of_eq ?_) hu
  congr 1
  linear_combination (r:ℝ)*he

end
end XII
