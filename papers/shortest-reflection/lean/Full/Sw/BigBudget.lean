import Sw.BigCharge
import Sw.BigMoment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Grid31 Reflection
variable {E : Finset ℕ} {u z : Word} {h l ρ : ℕ}

theorem plus_one (a : Design h l ρ z) :
    ∃ β, budget31 (wide_order l ρ+1) β ∧
      10000*frame31.Q*(2^β*scale31) ≤ 9986*(h*large) := by
  have r := order_range a.pos a.last a.rem
  by_cases t : h ≤ 2
  · have e := a.low_if_small t
    have m := a.rem
    refine ⟨0,.inl ⟨by unfold wide_order; omega,rfl⟩,?_⟩
    have c := price_product h
    have p : 2^0 ≤ cap h := by have := a.positive; unfold cap; omega
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) c
  refine ⟨2,.inr ⟨by omega,rfl⟩,?_⟩
  have p : 2^2 ≤ cap h := by unfold cap; omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) (price_product h)

theorem whole_bounded (d : Design h l ρ z) (p : Requests (h*large) E u) :
    ∃ B w, AlignedSites (h*large) (wide_order l ρ) (plan31 z) E u B w ∧
      BoundedMoment frame31.cycle (wide_order l ρ) B := by
  obtain ⟨β,e,t⟩ := plus_one d
  have g := (positive_length d.positive).1
  obtain ⟨a,extra⟩ := ordinary_big (invoice g e t (price_product h)) d.price d.usable
  have r := order_range d.pos d.last d.rem
  obtain ⟨B,w,j,m,_,v⟩ := charged31 a extra d.usable g r.1 r.2
  have f : 2^299*E.card ≤ h*large := by have := p.few; omega
  obtain ⟨y,q,b,e,_⟩ := moved j v (enough d.positive) d.support p.within f p.signs
  exact ⟨B,y,on_sites j p.within f p.signs q (fun i _ => b i) e,m⟩

end Refinement

end
end Shortest.Frequency
