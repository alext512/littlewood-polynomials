import Sw.Necessary

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection Grid31
set_option exponentiation.threshold 1200000
variable {n h i j s r ρ : ℕ} {f z u : Word} {σ : ℤ} {E : Finset ℕ}

/-- The arithmetic conditions on unscaled integer class sums at one primitive root. -/
structure RawTest (h s ρ : ℕ) (ζ : ℂ) (u : Word) : Prop where
  balance : ∀ j < 29791, ∑ i ∈ range 31, u (29791*i+j)=0
  capacity : ∀ i < 923521, Rays.Bounds (Rays.size (h*large) 923521 i) (u i)
  height : ∃ y ∈ Algebra.adjoin ℤ ({ζ}:Set ℂ),
    aeval ζ (poly 923521 u) = (1-ζ)^(29791*(1151147*30+s)+ρ)*y

def Coincide (n : ℕ) (f u : Word) :=
  ∀ i < 923521, Reflection.weight n 923521 f i = u i

variable {ζ : ℂ} {g : Word} {b : Bool}

theorem RawTest.normal (t : RawTest h s ρ ζ u) (hp : 0 < h) (lim : h ≤ 23)
    (q : 0 < s) (st : s < 31) (l : ρ < 29791) (root : IsPrimitiveRoot ζ 923521) :
    ∃ z, Design h s ρ z ∧ ∀ i < 923521, u i = (31:ℤ)^1151147*z i := by
  obtain ⟨z,ix,r⟩ := (lemma_six q (by omega) l u t.balance root).mp t.height
  have v (x : ℕ) (hx : x < 923521) :
      |z x| ≤ (cap h:ℤ) ∧ z x % 2 = (Rays.size (h*large) 923521 x:ℤ)%2 := by
    have a := site_cap (bounded_product lim) (by omega : x%29791 < 29791)
      (by omega : x/29791 < 31)
    rw [address,Nat.div_add_mod] at a
    have p := t.capacity x hx
    rw [r x hx,←show (scale31:ℤ)=(31:ℤ)^1151147 by rw [scale31,Nat.cast_pow]; rfl] at p
    exact cap_normalized p a ((by decide : Odd (31:ℕ)).pow)
  exact ⟨z,⟨hp,q,st,l,ix,fun x hx => (v x hx).2,fun x hx => (v x hx).1⟩,r⟩

theorem RawTest.from_word (hp : 0 < h) (lim : h ≤ 23) (q : 0 < s)
    (st : s < 31) (l : ρ < 29791) (root : IsPrimitiveRoot ζ 923521)
    (sg : Signs (h*large) f) (o : Vanishes (h*large) (wide_order s ρ) f)
    (e : Coincide (h*large) f u) : RawTest h s ρ ζ u := by
  obtain ⟨z,v,w⟩ := written_input hp lim q st l sg o
  have r (i : ℕ) (hi : i < 923521) : u i = (31:ℤ)^1151147*z i := (e _ hi).symm.trans (w _ hi)
  have g (j : ℕ) (hj : j < 29791) : ∑ i ∈ range 31, u (29791*i+j)=0 := by
    rw [sum_congr rfl fun i hi => r (29791*i+j) (address_lt hj (mem_range.mp hi)),
        ←mul_sum,v.tests.balance j hj,mul_zero]
  refine ⟨g,?_,(lemma_six q (by omega) l u g root).mpr ⟨_,v.tests,r⟩⟩
  intro i hi
  have a := row_capacity sg (by decide : 0 < 923521) hi
  have hw : Shortest.weight f 0 = f := by funext t; simp [Shortest.weight]
  rw [←row_slot,hw,slot_weight,e i hi] at a
  exact a

theorem same_law (r : ∀ i < 923521, u i = (31:ℤ)^1151147*z i) :
    FaceLaw h σ u ↔ FaceLaw h σ z := by
  unfold FaceLaw
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [r _ (Nat.mod_lt _ (by decide)),r i hi,mul_left_comm σ,
    mul_right_inj' (pow_ne_zero _ (by decide : (31:ℤ) ≠ 0))]

end
end Shortest.Frequency
