import Sw.Design

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f : Word}

/-- The entries here are literal sums of signs in classes. -/
def Writes (n : ℕ) (f z : Word) :=
  ∀ i < 923521, Reflection.weight n 923521 f i = (31:ℤ)^1151147 * z i

theorem writes (a : X^frame31.Q-1 ∣ plan31 z - poly n f) : Writes n f z := by
  intro i hi
  have v := (cycle_iff frame31.qpos).mp a i hi
  have hi' : i < frame31.Q := hi
  rw [map_sub,plan31,scalar_slot,direct_slot _ hi'] at v
  rw [← slot_weight]
  exact (sub_eq_zero.mp v).symm

theorem even_large (h : ℕ) : Even (h*large) := by
  have p := large_window.position
  apply Nat.even_iff.mpr
  rw [Nat.mul_mod,show large%2=0 by omega,mul_zero]
  rfl

theorem Design.survey (a : Design h s ρ z) :
    Survey frame31 (wide_order s ρ+1) (h*large) 2851000 := by
  have t := order_range a.pos a.last a.rem
  exact large_survey (by omega) (by omega) (large_binary.trans (positive_length a.positive).1)

theorem Design.ready (a : Design h s ρ z) :
    ∃ B u, Ready frame31 (wide_order s ρ) (h*large) (plan31 z) B u := by
  have l := (positive_length a.positive).1
  obtain ⟨β,e,t⟩ := a.budget
  have v := invoice31 l e t (price_product h)
  obtain ⟨g⟩ := v.matching a.price a.usable
  have length := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 4140 ≤ 5703028)).trans (large_binary.trans l)
  have p := order_range a.pos a.last a.rem
  obtain ⟨b,w,j,_⟩ := g.ready a.usable (p.2.trans (by decide)) (by decide)
    length (tuning31 _ p.1)
  exact ⟨b,w,j⟩

theorem Design.twins (a : Design h s ρ z) (v : FaceLaw h ((-1)^wide_order s ρ) z) :
    SymCycle (h*large) (wide_order s ρ) frame31.Q (plan31 z) ∧
    ∃ B u, Ready frame31 (wide_order s ρ) (h*large) (plan31 z) B u ∧
      Paired (h*large) (wide_order s ρ) B := by
  have l := positive_length a.positive
  obtain ⟨β,e,t⟩ := a.budget
  have p := order_range a.pos a.last a.rem
  have g : SymCycle (h*large) (wide_order s ρ) frame31.Q (plan31 z) :=
    tiles_flip z _ frame31.qpos l.2.2 v
  exact ⟨g,paired_ready31 l.1 e t (price_product h) p.1 p.2 a.usable g a.price⟩

theorem Design.word (a : Design h s ρ z) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧ Writes (h*large) f z := by
  obtain ⟨_,_,p⟩ := a.ready
  obtain ⟨f,s,o,v⟩ := p.exists_word a.survey (by decide)
  exact ⟨f,s,o,writes v⟩

theorem Design.mirror (a : Design h s ρ z) (v : FaceLaw h ((-1)^wide_order s ρ) z) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧ Writes (h*large) f z ∧
      Prescribed (h*large) (wide_order s ρ) f := by
  obtain ⟨g,_,_,p,t⟩ := a.twins v
  obtain ⟨f,s,o,j,e⟩ := p.reflects (even_large h) g t a.survey (by decide)
  exact ⟨f,s,o,writes j,e⟩

end
end Shortest.Frequency
