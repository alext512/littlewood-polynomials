import Sw.RawTest

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection Grid31
set_option exponentiation.threshold 1200000
variable {n h i j s r ρ : ℕ} {f z u : Word} {σ : ℤ} {E : Finset ℕ}

variable {ζ : ℂ} {g : Word} {b : Bool}

theorem Design.realize (d : Design h s ρ z)
    (law : b=true → FaceLaw h ((-1)^wide_order s ρ) z)
    (p : Requests (h*large) E g)
    (c : b=true → Consistent (h*large) (wide_order s ρ) E g) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧ Writes (h*large) f z ∧
      (b=true → Prescribed (h*large) (wide_order s ρ) f) ∧ Follows E g f := by
  by_cases a : b=true
  · obtain ⟨f,x,y,z,t,u⟩ := d.select_flip (law a) p (c a)
    exact ⟨f,x,y,z,fun _ => t,u⟩
  obtain ⟨f,x,y,z,u⟩ := d.select p
  exact ⟨f,x,y,z,fun j => (a j).elim,u⟩

theorem unscaled_profiles (hp : 0 < h) (lim : h ≤ 23)
    (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (root : IsPrimitiveRoot ζ 923521)
    (p : Requests (h*large) E g) (c : b=true → Consistent (h*large) (wide_order s ρ) E g)
    (u : Word) (exactly : Bool) :
    (RawTest h s ρ ζ u ∧ (b=true → FaceLaw h ((-1)^wide_order s ρ) u)) ↔
      ∃ f, Signs (h*large) f ∧ Vanishes (h*large) (wide_order s ρ) f ∧
        (exactly=true → moment (h*large) f (wide_order s ρ) ≠ 0) ∧
        Coincide (h*large) f u ∧
        (b=true → Prescribed (h*large) (wide_order s ρ) f) ∧ Follows E g f := by
  constructor
  · rintro ⟨t,law⟩
    obtain ⟨z,d,y⟩ := t.normal hp lim q st l root
    obtain ⟨f,x,r,w,v,a⟩ := d.realize (fun h => (same_law y).mp (law h)) p c
    exact ⟨f,x,r.1,fun _ => r.2,fun i hi => (w _ hi).trans (y i hi).symm,v,a⟩
  rintro ⟨f,x,r,_,w,v,_⟩
  refine ⟨RawTest.from_word hp lim q st l root x r w,fun j => ?_⟩
  obtain ⟨z,_,y⟩ := written_input hp lim q st l x r
  have read (i : ℕ) (hi : i < 923521) : u i = (31:ℤ)^1151147*z i :=
    (w _ hi).symm.trans (y _ hi)
  exact (same_law read).mpr (y.partner hp (v j))

end
end Shortest.Frequency
