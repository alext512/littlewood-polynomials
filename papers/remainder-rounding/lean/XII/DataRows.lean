import XII.Shortened

/-! What the even restoration preserves, including the zero at one and all retained rows away from Q. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {H G V U : ℤ[X]} {z : ℂ} {τ : ℝ}

theorem FullData.at_t (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) :
    cyclotomic t ℤ ∣ G - assigned P Z n k t τ := by
  have he := g.pin t h.idx (by rw [h.simple]; decide)
  rwa [Pin,if_pos rfl] at he

theorem FullData.zero (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hd : 0 < d) (he : d ≠ t)
    (hi : initialOrder P Q L d) :
    cyclotomic d ℤ ^ copies n k d ∣ G := by
  rcases Nat.eq_zero_or_pos (copies n k d) with hh|hh
  · rw [hh,pow_zero]; exact one_dvd _
  have hx := g.pin d (h.active_index hd hh) hh
  rwa [Pin,if_neg he,if_pos hi] at hx

theorem FullData.high (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hd : 0 < d) (ha : 0 < copies n k d)
    (hi : ¬initialOrder P Q L d) (hz : IsPrimitiveRoot z d) :
    ‖aeval z G‖ ≤ highCap n k d := by
  have he : d ≠ t := fun e => hi (e ▸ h.reserved)
  have hx := g.pin d (h.active_index hd ha) ha
  rw [Pin,if_neg he,if_neg hi] at hx
  exact hx z hz

theorem FullData.down (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hd : 0 < d) (he : d ∣ P*Q) :
    cyclotomic d ℤ ^ copies n k d ∣ G :=
  g.zero h hd (fun e => h.off (e ▸ he)) (Or.inl ((Nat.le_of_dvd h.s_pos he).trans h.s_lt.le))

theorem FullData.at_Q (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) : cyclotomic Q ℤ ^ (r+2) ∣ G := by
  rw [← h.q_copies]
  exact g.down h h.right.pos (dvd_mul_left _ _)

theorem FullData.at_s (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hz : IsPrimitiveRoot z (P*Q)) :
    aeval z G = 0 :=
  row_eval h.s_active h.s_pos hz (g.down h h.s_pos dvd_rfl)

theorem FullData.at_one (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) : (X-1)^k ∣ G := by
  have he := g.down h zero_lt_one (one_dvd _)
  rwa [copies_one,cyclotomic_one] at he

structure Changed (n k Q r : ℕ) (m : ℕ → ℕ) (G H V U : ℤ[X]) : Prop where
  word : OddWord n k false H
  move : Moved (4*k) m Q r V U
  agree : layers (4*k) m ∣ H - (G + 2 * alter (4*k) m Q r V U)

theorem FullData.change (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m) :
    ∃ H V U, Changed n k Q r m G H V U := by
  obtain ⟨V,U,hv⟩ := move_at h.right h.q_index m r
  have he : (2:ℤ[X]) ∣ G + 2 * alter (4*k) m Q r V U - ones ℤ n := by
    rw [add_sub_right_comm]
    exact dvd_add (odd_difference g.word.grade g.word.odd) (dvd_mul_right _ _)
  obtain ⟨H,hH,hh⟩ := h.restore (layers_monic _ _) (hd.dvd h.toRange) he
  exact ⟨H,V,U,hH,hv,hh⟩

theorem Changed.lower (c : Changed n k Q r m G H V U)
    (h : Balanced P Q r n k L) (hd : Deletion P Q n k m) :
    shortened k Q r m ∣ H-G := by
  have he := c.agree
  rw [hd.split h] at he
  refine telescope_dvd ((short_dvd _ _ r _).trans ((short_dvd _ _ (r+1) _).trans he)) ?_
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (alter_dvd _ _ _ _ _ _) _

theorem Changed.other (c : Changed n k Q r m G H V U)
    (h : Balanced P Q r n k L) (hd : Deletion P Q n k m)
    (ha : d ∈ Icc 1 (4*k)) (he : d ≠ Q) :
    cyclotomic d ℤ^m d ∣ H - G :=
  (short_side ha he _ _).trans (c.lower h hd)

theorem Changed.at_one (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) : (X-1)^k ∣ H := by
  have he := c.other h.toBalanced hd h.one_mem h.right.ne_one.symm
  rw [hd.one h.toPair,cyclotomic_one] at he
  simpa only [sub_add_cancel] using dvd_add he (g.at_one h)

end
end XII
