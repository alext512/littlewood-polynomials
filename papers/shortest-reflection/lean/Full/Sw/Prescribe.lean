import Sw.Enlarged
import Sw.FirstIndex

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f u : Word} {a b : Bool} {E : Finset ℕ}

theorem enough (hp : 0 < h) : 2^115 ≤ h*large :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 115 ≤ 5703028)).trans
    (large_binary.trans (positive_length hp).1)

theorem Design.support (d : Design h s ρ z) :
    wide_order s ρ+1+4*frame31.U^2 ≤ 2^55 := by
  have t := order_range d.pos d.last d.rem
  change wide_order s ρ+1+4*(2^25)^2 ≤ 2^55
  omega

/-- Theorem 7, unrestricted. All sites may be chosen after the profile. -/
theorem Design.select (d : Design h s ρ z) (p : Requests (h*large) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧
        Writes (h*large) f z ∧ Follows E u f := by
  obtain ⟨_,_,a⟩ := d.ready
  obtain ⟨f,w,v,g,t⟩ := a.choose (enough d.positive) d.support d.survey (by decide) p
  exact ⟨f,w,v,writes g,t⟩

/-- Theorem 7, prescribed symmetry. The prescribed set itself need not be closed. -/
theorem Design.select_flip (d : Design h s ρ z)
    (v : FaceLaw h ((-1)^wide_order s ρ) z)
    (p : Requests (h*large) E u) (c : Consistent (h*large) (wide_order s ρ) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧
        Writes (h*large) f z ∧ Prescribed (h*large) (wide_order s ρ) f ∧
        Follows E u f := by
  obtain ⟨g,_,_,a,t⟩ := d.twins v
  obtain ⟨f,w,y,l,e,j⟩ := a.choose_flip (enough d.positive) d.support d.survey
    (by decide) (even_large h) g t p c
  exact ⟨f,w,y,writes l,e,j⟩

theorem sparse_at (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) (e : s ≤ score h (wide_order s ρ) b)
    (p : Requests (h*large) E u) (c : b = true → Consistent (h*large) (wide_order s ρ) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧
        Follows E u f ∧ (b = true → Prescribed (h*large) (wide_order s ρ) f) := by
  obtain ⟨z,v⟩ := (score_law x _ _ _ q (by omega)).mpr e
  have g := Design.of_row v hp q st l
  have n := positive_length hp
  by_cases a : b = true
  · have t := repeat_flip (wins_case _ v a) (pow_ne_zero _ (by decide)) n.2.2
      (residue_product large_window h)
    obtain ⟨f,sg,ord,_,fp,u⟩ := g.select_flip t p (c a)
    exact ⟨f,sg,ord,u,fun _ => fp⟩
  obtain ⟨f,sg,ord,_,u⟩ := g.select p
  exact ⟨f,sg,ord,u,fun e => (a e).elim⟩

end
end Shortest.Frequency
