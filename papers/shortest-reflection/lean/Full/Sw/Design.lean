import Sw.Proportion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

/-- A profile for Theorem 7, divided by D. No realization hypothesis. -/
structure Design (h s ρ : ℕ) (z : Word) : Prop where
  positive : 0 < h
  pos : 0 < s
  last : s < 31
  rem : ρ < 29791
  tests : Input 31 29791 s ρ z
  par : ∀ i < 923521, z i%2 = (Rays.size (h*large) 923521 i:ℤ)%2
  small : ∀ i < 923521, |z i| ≤ (cap h:ℤ)

def FaceLaw (h : ℕ) (σ : ℤ) (z : Word) :=
  ∀ i < 923521, z ((h*large-1-i)%923521) = σ * z i

def plan31 (z : Word) := C ((frame31.P:ℤ)^1151147)*poly frame31.Q z

variable {h n i s ρ j : ℕ} {σ : ℤ} {z : Word}

theorem Design.of_row (a : Wins (width h) (cap h) s σ z) (p : 0 < h)
    (q : 0 < s) (t : s < 31) (v : ρ < 29791) : Design h s ρ (repeat31 h z) :=
  ⟨p,q,t,v,repeat_input a t v,repeat_parity a (residue_product large_window h),
    fun i _ => repeat_bound a i⟩

theorem Design.row (a : Design h s ρ z) (l : j < 29791) :
    Wins (width h) (cap h) s 0 (rot (offset h) (piece z j)) := by
  have v : SmallRows s (piece z j) := a.tests.low j l
  refine ⟨⟨?_,v.spin a.last _ ((residue_shape h).2.2.2.trans (by decide)),.inl rfl⟩,?_⟩
  · intro i hi
    let t := (i+offset h)%31
    have e : t < 31 := by unfold t; omega
    have m := address_lt l e
    refine ⟨a.small _ m,(a.par _ m).trans ?_⟩
    exact (site_parity (residue_product large_window h) l e).trans (turn_parity h hi)
  · rw [rot_sum]
    exact a.tests.balance j l

theorem Design.low_if_small (a : Design h s ρ z) (u : h ≤ 2) : s < 14 := by
  by_contra v
  obtain ⟨b,t⟩ := a.row (j:=0) (by decide)
  have f : Block14.Pass (width h) (cap h) (rot (offset h) (piece z 0)) :=
    ⟨⟨b.pos,fun i hi => b.low i (by omega)⟩,t⟩
  have p := a.positive
  rcases (show h=1 ∨ h=2 by omega) with rfl|rfl
  · exact Block14.decisive.1 _ f
  · exact Block14.decisive.2.1 _ f

theorem wide_charge (s ρ : ℕ) :
    frame31.need (wide_order s ρ) ≤
      1151147*frame31.Q.totient+(frame31.P^frame31.m*s+ρ) := by
  rw [need31,arity31,show frame31.P^frame31.m=29791 by decide,wide_order]
  omega

theorem Design.usable (a : Design h s ρ z) :
    Admitted frame31 (h*large) (wide_order s ρ) (plan31 z) := by
  have r := order_range a.pos a.last a.rem
  have ok := allow31 (r:=wide_order s ρ) (by omega) (by omega)
    (dvd_mul_left large h) (positive_length a.positive).2.1
  exact Input.admit (s:=frame31) (a:=1151147) (h:=s) (ρ:=ρ) (z:=z)
    a.tests a.pos a.last a.rem a.par (wide_charge s ρ) ok

theorem Design.price (a : Design h s ρ z) :
    Represent frame31.endTag (plan31 z) (cap h*scale31) :=
  scaled_represent frame31 z 1151147 a.tests.balance a.small

theorem Design.budget (a : Design h s ρ z) :
    ∃ β, budget31 (wide_order s ρ) β ∧
      10000*frame31.Q*(2^β*scale31) ≤ 9986*(h*large) := by
  have r := order_range a.pos a.last a.rem
  by_cases t : h ≤ 2
  · have l := a.low_if_small t
    have m := a.rem
    refine ⟨0,.inl ⟨by unfold wide_order; omega,rfl⟩,?_⟩
    have c := price_product h
    have p : 2^0 ≤ cap h := by have := a.positive; unfold cap; omega
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) c
  refine ⟨2,.inr ⟨by omega,rfl⟩,?_⟩
  have p : 2^2 ≤ cap h := by unfold cap; omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) (price_product h)

end
end Shortest.Frequency
