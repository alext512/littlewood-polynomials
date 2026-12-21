import Sw.ChainResidue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

def reduceAt (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    ringAt ζ →+* ZMod p where
  toFun := residue p
  map_zero' := by
    simpa only [map_zero,eval_zero,Int.cast_zero] using residue_at hp e prim 0
  map_one' := by
    simpa only [map_one,eval_one,Int.cast_one] using residue_at hp e prim 1
  map_add' := by
    intro x y
    obtain ⟨A,rfl⟩ := atRoot_surjective ζ x
    obtain ⟨B,rfl⟩ := atRoot_surjective ζ y
    rw [←map_add,residue_at hp e prim,residue_at hp e prim,residue_at hp e prim,eval_add,Int.cast_add]
  map_mul' := by
    intro x y
    obtain ⟨A,rfl⟩ := atRoot_surjective ζ x
    obtain ⟨B,rfl⟩ := atRoot_surjective ζ y
    rw [←map_mul,residue_at hp e prim,residue_at hp e prim,residue_at hp e prim,eval_mul,Int.cast_mul]

theorem quotient (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    Function.Surjective (reduceAt hp e prim) ∧
    ∀ x, reduceAt hp e prim x = 0 ↔ uniform ζ ∣ x := by
  constructor
  · intro y
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨m, map_intCast _ _⟩
  intro x
  obtain ⟨F,rfl⟩ := atRoot_surjective ζ x
  change residue p (atRoot ζ F) = 0 ↔ _
  rw [residue_at hp e prim,ZMod.intCast_zmod_eq_zero_iff_dvd,uniform_dvd hp e prim]

theorem prime (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    Prime (uniform ζ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have q := (quotient hp e prim).2
  refine ⟨?_,?_,?_⟩
  · intro h
    have a := uniform_val ζ
    rw [h] at a
    have z : ζ = 1 := by exact (sub_eq_zero.mp a.symm).symm
    have ne : 1 < d := by rw [e]; exact one_lt_pow₀ hp.one_lt (by omega)
    exact ne.ne (prim.unique (by rw [z]; exact IsPrimitiveRoot.one)).symm
  · intro h
    have z := (q 1).mpr h.dvd
    rw [map_one] at z
    exact one_ne_zero z
  intro x y
  rw [←q,←q,←q,map_mul,mul_eq_zero]
  exact id

end Factors

end
end Shortest.Frequency
