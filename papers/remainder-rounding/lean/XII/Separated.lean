import XII.TwoClasses

/-! Both deletion cases at a finite good grid point, with the same good class and a possibly different bad one. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {H G V U : ℤ[X]} {w : ℝ[X]} {γ : ℝ}

theorem FullData.separate (g : FullData P Q n k L t Z (tolerance n r γ) G)
    (h : Tuned P Q r n k L t Z (tolerance n r γ)) (hd : Deletion P Q n k m)
    (p : Frame.Prices Q n k r L (1/4)) (hs : Frame.Room n (4*k) (Frame.amplitude n) (tolerance n r γ))
    (hc : Common n k G w (1-tolerance n r γ)) (hcnt : Count n k G (Neither n))
    (gap : 6*Real.exp (γ*r) < 2*Real.exp ((r:ℝ)*rate P + b n k P*rate Q)) :
    ∃ H, Separation n k Q r (tolerance n r γ) (layers (4*k) m) G H := by
  obtain ⟨H,V,U,c⟩ := g.change h hd
  have hm := layers_monic (4*k) m
  have hl := hd.dvd h.toRange
  have hn := shortened_monic k Q (r+1) m
  have hd' := hd.last_quotient h.toBalanced
  refine ⟨H,hm,hc.weaken hm hl,pass_of_lift hm c.word (c.at_one h hd g)
    ((Frame.bad_face h g hd c).lift p h g hs),?_,?_,?_,?_,
    hcnt.exact_on h.toRange hm hl,?_,?_⟩
  · rw [hd.first_quotient h.toBalanced]
    exact c.lower h.toBalanced hd
  · rw [hd.split h.toBalanced]
    exact short_main _ _ _ _
  · intro z hz
    exact ⟨fun _ hi => jet_zero h.right.pos hz (g.at_Q h) hi,
      fun _ hi => jet_zero h.right.pos hz (c.lower_Q h hd g) hi,c.first h hd g hz⟩
  · rw [hd']
    exact fun he => c.different h hd g ((mod_eq_iff hn).mp he)
  · intro W hw he
    rw [hd'] at he
    exact c.forbidden h hd g gap hw ((mod_eq_iff hn).mp he)
  intro W hw he
  have hh := (mod_eq_iff hm).mp he
  rw [hd.split h.toBalanced] at hh
  exact c.forbidden h hd g gap hw ((short_dvd _ _ (r+1) _).trans hh)

structure Examples (P Q r n k : ℕ) (τ : ℝ) : Prop where
  positive : 0 < τ
  small : τ ≤ 1/8
  even : Even n
  range : 0 < k ∧ k < n
  listed : copies n k (P*Q) = 1
  right : b n k Q = r ∧ copies n k Q = r+2
  guards : Guards n k
  slack_ok : slack n k ≤ τ
  data : ∃ G : ℤ[X], (∃ W, Common n k G W (1-τ)) ∧ Count n k G (Neither n) ∧
    (∃ H, Separation n k Q r τ (modulus n k /ₘ cyclotomic (P*Q) ℤ) G H) ∧
    (P.minFac = 2 → ∃ H, Separation n k Q r τ (pureList n k) G H)

theorem Tuned.examples (h : Tuned P Q r n k L t Z (tolerance n r γ))
    (p : Frame.Prices Q n k r L (1/4)) (hs : Frame.Room n (4*k) (Frame.amplitude n) (tolerance n r γ))
    (hm : slack n k ≤ tolerance n r γ)
    (gap : 6*Real.exp (γ*r) < 2*Real.exp ((r:ℝ)*rate P + b n k P*rate Q)) :
    Examples P Q r n k (tolerance n r γ) := by
  obtain ⟨G,g⟩ := h.prepare
  obtain ⟨W,hc⟩ := g.real_pass h p hs
  have hcnt := inward_count h.toGuards hm hc
  refine ⟨h.quant.pos,h.quant.small,h.even,⟨h.pos,h.order⟩,h.active,⟨h.low,h.q_copies⟩,
    h.toGuards,hm,G,⟨W,hc⟩,hcnt,?_,?_⟩
  · rw [h.delete_quotient]
    exact g.separate h (Or.inl rfl) p hs hc hcnt gap
  intro hp
  rw [h.pure_eq]
  exact g.separate h (Or.inr ⟨hp,rfl⟩) p hs hc hcnt gap

end
end XII
