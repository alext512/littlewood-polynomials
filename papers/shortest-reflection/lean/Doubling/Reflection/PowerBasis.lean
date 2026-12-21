import Reflection.Generator

open Polynomial
namespace Reflection

/-- The order-(2l-1) residue in the finite power basis. The premise
specifies the residue at this order, without the individual signs. -/
def Residue (l : ℕ) (V : Family) :=
  ∃ a : ZMod 3, a ≠ 0 ∧ ∀ i < l,
    ((V i).1 : ZMod 3) = a * ((X-1 : (ZMod 3)[X])^(2*l-1)).coeff i ∧
    ((V i).2 : ZMod 3) = a * ((X-1 : (ZMod 3)[X])^(2*l-1)).coeff (i+l)

def EvenPairs (l : ℕ) (V : Family) :=
  ∀ i < l, (V i).1%2 = 0 ∧ (V i).2%2 = 0

variable {l : ℕ} {V : Family}

theorem Residue.opposite (a : Residue l V) (e : ∃ t : ℕ, l = 3^t) :
    ∃ b : ZMod 3, b ≠ 0 ∧ ∀ i < l, ((V i).1 : ZMod 3) = -b ∧ ((V i).2 : ZMod 3) = b := by
  obtain ⟨b,hb,h⟩ := a
  refine ⟨b,hb,?_⟩
  intro i hi
  obtain ⟨u,v⟩ := generator_coeff e hi
  obtain ⟨h1,h2⟩ := h i hi
  rw [h1,h2,u,v,mul_neg_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem Residue.regular (a : Residue l V) (e : ∃ t : ℕ, l = 3^t)
    (even : EvenPairs l V) : ∀ i < l, Regular (V i) := by
  obtain ⟨b,hb,h⟩ := a.opposite e
  intro i hi
  obtain ⟨h1,h2⟩ := h i hi
  refine ⟨(even i hi).1,(even i hi).2,?_,?_⟩
  · intro eq
    have d : ((V i).1 : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.dvd_iff_emod_eq_zero.mpr eq)
    exact (neg_ne_zero.mpr hb) (h1.symm.trans d)
  · apply Int.dvd_iff_emod_eq_zero.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_add,h1,h2,neg_add_cancel]

end Reflection
