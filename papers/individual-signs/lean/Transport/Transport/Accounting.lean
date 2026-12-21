import Transport.Sites

/-! Sum over the actual final signs. Count a point by its unique address
only in the difference between the two sums. -/
namespace Transport

open Finset

variable {d : ℕ} {B G : Type*} {D : Layout B G d}

theorem orbit_zero (hd : Fits D) (w : G → ℤ) (g : G) {h : ℕ} (hh : h < d.choose 2) :
    (∑ τ : Rearr d, initial w (g, τ) * D.orbit g τ ^ h) = 0 := by
  simp only [initial, mul_assoc, ← mul_sum, reading_cancel (hd.free g) hh, mul_zero]

theorem good_zero [Fintype G] (hd : Fits D) (w : G → ℤ) {h : ℕ} (hh : h < d.choose 2) :
    (∑ u : Good G d, initial w u * point D u ^ h) = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun g _ => orbit_zero hd w g hh

theorem charged [Fintype B] [Fintype G] (hd : Fits D) {w : G → ℤ} (hw : Oriented D w)
    (h : ℕ) :
    (∑ u : Good G d, after D w u * point D u ^ h) -
        (∑ u : Good G d, initial w u * point D u ^ h) =
      ∑ a : Address D.A d, change (desired D a) (D.motion a.1 a.2.val) h := by
  rw [← sum_sub_distrib]
  symm
  apply Fintype.sum_of_injective D.target (disjoint_hits hd)
  · intro u hu
    rw [untouched D w u hu, sub_self]
  · intro a
    rw [at_hit, hw.2 a, hd.lands a]
    rfl

theorem per_source (hd : Fits D) (b : B) {h : ℕ} (hh : h < d.choose 2) :
    (D.A b).sign * D.source b ^ h +
      (∑ i : Fin (count (D.A b)), ∑ σ : Moving d,
        change (desired D (⟨b, i⟩, σ)) (D.motion ⟨b, i⟩ σ.val) h) =
        D.A b * D.source b ^ h := by
  rw [← recover (hd.odd b) (D.source b) h]
  congr 1
  apply sum_congr rfl
  intro i _
  exact one_copy (D.A b).sign (hd.affine ⟨b, i⟩) (hd.origin ⟨b, i⟩) hh

variable [Fintype B] [Fintype G]

/-- Moment on the disjoint sum of bad sites and good orbit positions. -/
noncomputable def moment (D : Layout B G d) (w : G → ℤ) (h : ℕ) : ℤ :=
  ∑ u : Site B G d, signs D w u * position D u ^ h

theorem transfer (hd : Fits D) {w : G → ℤ} (hw : Oriented D w)
    {h : ℕ} (hh : h < d.choose 2) :
    moment D w h = ∑ b, D.A b * D.source b ^ h := by
  have hc := charged hd hw h
  rw [good_zero hd w hh, sub_zero] at hc
  conv_rhs at hc =>
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  unfold moment
  rw [Fintype.sum_sum_type]
  change (∑ b, (D.A b).sign * D.source b ^ h) +
    (∑ u : Good G d, after D w u * point D u ^ h) = _
  rw [hc, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => per_source hd b hh

end Transport
