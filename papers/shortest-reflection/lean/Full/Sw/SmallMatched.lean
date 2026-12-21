import Sw.SmallNear
import Sw.SmallJoint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}

theorem left_cases (h : v ∈ s.fresh.erase (tag s.P 6)) (eq : s.m=7) :
    v ∈ s.flex ∧ ((∃ i < 6, v = tag s.P i) ∨
      (v.1 ≠ s.P ∧ v.1 ≠ 2 ∧ s.cut v.2 < v.1)) := by
  obtain ⟨e,g⟩ := mem_erase.mp h
  obtain ⟨f,t⟩ := s.get_fresh _ g
  refine ⟨t,?_⟩
  by_cases a : v.1=s.P
  · have u := (s.flex_member _ t).2.2 a
    have r : v.2 ≠ 6 := fun j => e (Prod.ext a j)
    have l : v.2 ≠ s.m := fun j => f (Prod.ext a j)
    exact .inl ⟨_,show v.2 < 6 by omega,Prod.ext a rfl⟩
  exact .inr ⟨a,(show s.Free v from (mem_filter.mp t).2).resolve_left a⟩

theorem extra_term (s : Frame) (es : s = frame3) {v : Tag} {F : ℤ[X]} (p : v ∈ s.flex)
    (z : (∃ i < 6, v = tag s.P i) ∨ (v.1 ≠ s.P ∧ v.1 ≠ 2 ∧ s.cut v.2 < v.1))
    (h : Wide s v H G F) :
    Nonempty (Term s v H small denom (tariff v) G) := by
  rcases z with ⟨i,hi,rfl⟩|⟨e,a,b⟩
  · have eq : s.P = 3 := by rw [es]; rfl
    apply make_shifted p h eq _ _ _ (by rw [es])
    · rw [es]; exact (six hi).2.2.more (tariff_three _)
    · rw [es]; exact (six hi).1
    rw [es]; exact (six hi).2.1
  have g := s.flex_member v p
  have f : 2*s.padding H ≤ small := by rw [es]; exact le_trans (by decide +kernel) size
  have cost : 2*denom*idx v*4*v.1^s.bill H v ≤ small*tariff v := by
    rw [es] at e b g ⊢
    exact outer_charge3 g.1 g.2.1 a b e
  obtain ⟨W,k,d,u,t,m⟩ := outside_can p e positive f cost
  exact h.term p d u t m

theorem all_extra {pay : Tag → ℕ} (e : s.m=7)
    (wide : ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v H G Y)
    (ok : ∀ {v F}, v ∈ s.flex → ((∃ i < 6, v = tag s.P i) ∨
      (v.1 ≠ s.P ∧ v.1 ≠ 2 ∧ s.cut v.2 < v.1)) → Wide s v H G F →
      Nonempty (Term s v H small denom (pay v) G)) :
    ∀ v ∈ s.fresh.erase (tag s.P 6), Nonempty (Term s v H small denom (pay v) G) := by
  intro v hv
  obtain ⟨Y,y⟩ := wide v hv
  exact ok (left_cases hv e).1 (left_cases hv e).2 y

theorem paired_part {pay : Tag → ℕ} (u : 6 < s.m)
    (j : ℕ → ℕ) (g : ℕ → ℕ)
    (a : Nonempty (SiteTerm s (tag s.P 6) H small denom j G))
    (b : Nonempty (SiteTerm s s.endTag H small denom g G))
    (c : ∀ i, j i + g i ≤ pay (tag s.P 6) + pay s.endTag)
    (d : ∀ v ∈ s.fresh.erase (tag s.P 6), Nonempty (Term s v H small denom (pay v) G)) :
    Nonempty (Portion s H small denom s.flex pay G) :=
  two_sites (before_last u) a b c d

theorem fitted (h : Rounded small F) :
    Nonempty (Portion frame3 H small denom frame3.flex tariff F) := by
  apply paired_part (s:=frame3) (pay:=tariff) (G:=F) (by decide) jet_fee primary_fee (jet_term h) (principal_term h) tariff_sites
  exact all_extra (s:=frame3) (G:=F) (pay:=tariff) rfl h.done (extra_term _ rfl)

theorem matched : ∃ a : Matched frame3 H small denom maxFee main, Paired small H a.A := by
  obtain ⟨F,z⟩ := rounded
  obtain ⟨T⟩ := fitted z
  have h := z.left
  exact ⟨⟨F,T.Z,T.cost,T.positive,h.odd,h.len,T.len,h.start,h.endHit,T.matching h.start,
    fun i => (T.flat i).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast total)
      T.positive.le)⟩,z.paired⟩

end Little

end
end Shortest.Frequency
