import XII.JetData
import XII.Projection

/-! The obstruction for any actual sign word after dropping the last derivative, retaining the factor two. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {H G V U W : ℤ[X]} {z : ℂ} {τ γ : ℝ}

theorem Changed.factorization (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G)
    (hw : Littlewood n W) (he : shortened k Q (r+1) m ∣ W-H) :
    ∃ B : ℤ[X], W = G + 2 * shortened k Q r m * (V + cyclotomic Q ℤ * B) := by
  let A := shortened k Q r m
  let D := shortened k Q (r+1) m
  have hh := c.agree
  rw [hd.split h.toBalanced,alter_split] at hh
  have hv : D ∣ W - (G + 2 * (A*V + D*U)) :=
    telescope_dvd he ((short_dvd _ _ (r+1) _).trans hh)
  have ho : (2:ℤ[X]) ∣ W - (G + 2 * (A*V + D*U)) := by
    rw [← sub_sub]
    apply dvd_sub _ (dvd_mul_right _ _)
    have hg := odd_difference g.word.grade g.word.odd
    have hc := odd_difference hw.1 hw.odd
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hc hg
  obtain ⟨B,hB⟩ := odd_quotient (shortened_monic _ _ _ _) ho hv
  refine ⟨U+B,?_⟩
  have hb : D = cyclotomic Q ℤ * A := higher_short _ _ _ _
  change W - (G + 2 * (A*V + D*U)) = 2*D*B at hB
  rw [hb] at hB
  change W = G + 2 * A * _
  linear_combination hB

theorem retained_eval (h : Tuned P Q r n k L t Z τ)
    (ha : d ∈ Icc 1 (4*k)) (hm : 0 < m d) (hz : IsPrimitiveRoot z d)
    (he : shortened k Q r m ∣ W-G) : aeval z W = aeval z G := by
  by_cases hh : d = Q
  · subst d
    exact row_congr h.grid.parameter h.right.pos hz ((short_main _ _ _ _).trans he)
  exact row_congr hm (mem_Icc.mp ha).1 hz ((short_side ha hh _ _).trans he)

theorem FullData.preserves (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (he : shortened k Q r m ∣ W-G) :
    (∀ w : ℂ, IsPrimitiveRoot w t → aeval w W = aeval w (assigned P Z n k t τ)) ∧
    ∀ a : ℕ, 0 < a → a ∣ parent P Q → ∀ w : ℂ, IsPrimitiveRoot w a → aeval w W = 0 := by
  constructor
  · intro w hw
    rw [retained_eval h h.idx (by rw [hd.at_t h.toCompanion]; decide) hw he]
    rw [← sub_eq_zero,← _root_.map_sub]
    exact (cyclo_dvd_iff h.pos_t hw _).mp (g.at_t h)
  intro a ha hu w hw
  have hs := hu.trans (parent_dvd P Q)
  have hx := h.down hs
  rw [retained_eval h (h.active_index ha hx) (hd.parents h.toBalanced hu) hw he]
  exact row_eval hx ha hw (g.down h ha hs)

theorem Changed.forbidden (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z (tolerance n r γ)) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z (tolerance n r γ) G)
    (gap : 6*Real.exp (γ*r) < 2*Real.exp ((r:ℝ)*rate P + b n k P*rate Q))
    (hw : Littlewood n W) : ¬shortened k Q (r+1) m ∣ W-H := by
  intro he
  obtain ⟨B,hB⟩ := c.factorization h hd g hw he
  obtain ⟨ht,hp⟩ := g.preserves h hd (W:=W)
    (telescope_dvd ((short_dvd _ _ _ _).trans he) (c.lower h.toBalanced hd))
  apply (not_le_of_gt gap)
  apply h.toPair.distance (hd.smaller h.toBalanced) (fun _ hz => hd.nonzero h.toBalanced hz)
    c.move.unit B (H:=W) _ (fun _ hz => h.incompatible hw ht hp hz)
  intro w hz
  rw [hB,_root_.map_add,g.at_s h hz,zero_add]

end
end XII
