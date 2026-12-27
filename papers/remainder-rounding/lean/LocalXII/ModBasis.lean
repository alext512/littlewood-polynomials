import LocalXII.ExampleGcd
import LocalXII.ExampleCol
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Modular

abbrev F := ZMod 101
instance prime : Fact (Nat.Prime 101) := ⟨by decide⟩
def core := SignReserve.lifts F base
def source := SignReserve.lifts F relation

theorem core_degree : core.natDegree = 3 :=
  (base_monic.natDegree_map _).trans base_degree

theorem core_ne : core ≠ 0 := (base_monic.map _).ne_zero

theorem source_degree : source.natDegree = 11 := by
  refine le_antisymm (natDegree_map_le.trans relation_signed.degree.le) ?_
  apply le_natDegree_of_ne_zero
  rw [source,SignReserve.lifts,coeff_map,by_index]
  change ((mask 11:ℤ):F) ≠ 0
  decide

theorem factor (b : ℕ) : core ∣ expand F b source := by
  unfold core source SignReserve.lifts
  rw [← map_expand]
  exact Polynomial.map_dvd _ (common b)

theorem reduce : source = core*(1-X^4-X^8) := by
  simp only [source,core,SignReserve.lifts,relation,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_one,map_X]

def bezOne (x : F[X]) :=
  let t := x^4
  C (1/2:F) * ((8-(2*t+3)*(3-t+t^2))*(2-t-t^2)-2)

def bezTwo (x : F[X]) :=
  C (1/2:F) * (1-x) * (2+x^4) * (2*x^4+3)

theorem one_small : (bezOne X).natDegree ≤ 20 := by
  unfold bezOne
  apply (natDegree_C_mul_le _ _).trans
  compute_degree!

theorem two_small : (bezTwo X).natDegree ≤ 9 := by
  unfold bezTwo
  compute_degree!

theorem linear :
    core = bezOne X * source + bezTwo X * expand F 2 source := by
  have two : (2:F[X]) = C 2 := by rw [map_ofNat]
  have half : C (1/2:F) * (2:F[X]) = 1 := by
    rw [two,← _root_.map_mul,div_mul_cancel₀ _ (by decide : (2:F) ≠ 0),C_1]
  simp only [bezOne,bezTwo,core,source,SignReserve.lifts,relation,base,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,map_X,_root_.map_mul,_root_.map_sub,
    _root_.map_one,_root_.map_pow,expand_X]
  linear_combination -((1-X)*(1-X^2)) * half

end Modular

end Demo

end
end LocalXII
