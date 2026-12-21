import Arithmetic.Variation

/-! Finite pair criterion. Either projection can pay for its own
replacement. If neither can do so, smoothing the original table pays
for the initial cut. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def reserve (m : ℕ) (E : ℝ) := 2*(m:ℝ)^25*E

structure PairBudget (m n T J L B : ℕ) (δ ρ E U V F : ℝ) : Prop where
  lower : 8 ≤ B
  upper : B ≤ T
  cost : δ*n + smoothError m T J B + 2*(m:ℝ)^290*J ≤ ρ*n/2
  large : (J:ℝ)*B + J + 12*reserve m U ≤ F
  small : (L:ℝ)*(4*reserve m U + 4*reserve m V) ≤ J*(T:ℝ)
  slack : (128*L:ℝ)*reserve m E ≤ J*(B:ℝ)

variable {m n k T J L M B p : ℕ} {u : ℕ → ℝ} {G : ℤ[X]} {s t l q : Finset ℕ}
    {ρ δ E U V F : ℝ} {r : Bool}

theorem Realizes.restrict (h : Realizes n (orderPoly m k) (listPoly t) G u)
    (ht : l ⊆ t) : Realizes n (orderPoly m k) (listPoly l) G u :=
  (Polynomial.map_dvd _ (mul_dvd_mul_left _ (list_dvd ht))).trans h

theorem Cut.projected (hc : Cut s l L) (hs : Roster m k s)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (h : Grid n T J) (hL : L ∣ J)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u) (hub : ∀ j < n, |u j| ≤ 1-ρ)
    (ht : l ⊆ t) (he : Affordable k n s l E) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : δ ≤ 1)
    (hslack : reserve m E ≤ slack T J (projectTable J L (table J u)))
    (hbudget : δ*n + 2*(m:ℝ)^290*J ≤ ρ*n/2) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) :=
  hc.restore hs hn hn' h hL (ha.restrict ht) (hu.restrict ht)
    (fun j hj => (hub j hj).trans (sub_le_self _ hρ)) he hρ hρ' hδ
    ((h.bound hub).project (table_periodic J u) h.cols L)
    (hc.project_preserves (table_periodic J u) h.cols hL _ _ _) hslack
    (by simpa only [add_zero] using hbudget)

theorem Cut.direct (hc : Cut s t J) (hs : Roster m k s)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (h : Grid n T J)
    (hu : Feasible n r (orderPoly m k) (listPoly t) G (1-ρ))
    (he : Affordable k n s t E) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : δ ≤ 1)
    (hslack : reserve m E ≤ (T:ℝ)*J*ρ)
    (hbudget : δ*n + 2*(m:ℝ)^290*J ≤ ρ*n/2) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) := by
  obtain ⟨ha,u,hb,hw⟩ := hu
  exact hc.restore hs hn hn' h dvd_rfl ha hw
    (fun j hj => (hb j hj).trans (sub_le_self _ hρ)) he hρ hρ' hδ
    (h.bound hb) (Preserves.refl _ _ _ _ _ _ _) (hslack.trans (h.bound hb).slack)
    (by simpa only [add_zero] using hbudget)

theorem PairBudget.basic (h : PairBudget m n T J L B δ ρ E U V F) :
    δ*n + 2*(m:ℝ)^290*J ≤ ρ*n/2 := by
  have he : 0 ≤ smoothError m T J B := by
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)) (Nat.cast_nonneg _))
  exact le_trans (add_le_add (le_add_of_nonneg_right he) le_rfl) h.cost

theorem Cut.variation (hc : Cut s t J) (hs : Roster m k s) (ht : Roster m k t)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (h : Grid n T J)
    (h₀ : Cut s l L) (hL : L ∣ J) (hl : l ⊆ t) (h₁ : Cut s q M) (hM : M ∣ J) (hq : q ⊆ t)
    (hp : Lone p t) (hd : ¬p ∣ n) (hpM : ¬p ∣ M)
    (hu : Feasible n r (orderPoly m k) (listPoly t) G (1-ρ))
    (he : Affordable k n s t E) (hU : Affordable k n s l U) (hV : Affordable k n s q V)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : δ ≤ 1)
    (hb : PairBudget m n T J L B δ ρ E U V (Real.exp (score k p))) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) := by
  obtain ⟨ha,u,hub,hw⟩ := hu
  let f := table J u
  by_cases hu : reserve m U ≤ slack T J (projectTable J L f)
  · exact h₀.projected hs hn hn' h hL ha hw hub hl hU hρ hρ' hδ hu hb.basic
  by_cases hv : reserve m V ≤ slack T J (projectTable J M f)
  · exact h₁.projected hs hn hn' h hM ha hw hub hq hV hρ hρ' hδ hv hb.basic
  have hu' := le_of_not_ge hu
  have hv' := le_of_not_ge hv
  have hw' : ∀ j < n, |u j| ≤ 1 := fun j hj => (hub j hj).trans (sub_le_self _ hρ)
  obtain ⟨d,hMd,hD⟩ := hp.motion ht hd ha.1 hw hw' h (hc.keep p hp.mem) hpM
  have hh := Arithmetic.variation (table_periodic J u) (h.bound hw') h.cols hL hM
    hb.lower hb.upper hMd hD hu' hv' hb.large hb.small
  have hp0 : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hL h.cols
  have ht' : 0 < B := by have := hb.lower; omega
  have hslack := le_of_mul_le_mul_left (hb.slack.trans hh) (by positivity : 0 < 128*(L:ℝ))
  exact hc.restore hs hn hn' h dvd_rfl ha hw hw' he hρ hρ' hδ ((h.bound hub).smooth ht' hb.upper)
    (smooth_preserves hs hc.sub (h.bound hw') ht' hb.upper) hslack hb.cost

end
end Arithmetic
