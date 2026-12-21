import Sw.OrbitBase

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

def entry (d : ℕ) (u : Seq ℂ) (z : ℂ) := tone z d u 0

theorem entry_op (hd : 0 < d) (prim : IsPrimitiveRoot z d) (c : Repeats d v) (A : ℤ[X]) :
    entry d (act A v) z = aeval z A * entry d v z := by
  rw [entry,entry,←tone_act]
  exact (tone_eigen prim.pow_eq_one (prim.ne_zero hd.ne') c).op A 0

theorem entry_int (h : Integral v) (d : ℕ) :
    ∃ B : ℤ[X], ∀ z, entry d v z = aeval z⁻¹ B := by
  choose g e using h
  refine ⟨poly d g,fun z => ?_⟩
  rw [entry,tone,poly,Obstruction.polynomial,map_sum]
  apply sum_congr rfl
  intro i _
  rw [zero_add,e,map_mul,aeval_C,map_pow,aeval_X,mul_comm]
  rfl

theorem entry_live (hd : 0 < d) (prim : IsPrimitiveRoot z d) (h : Integral v)
    (kill : act (phi d) v = 0) (live : v ≠ 0) : entry d v z ≠ 0 := by
  obtain ⟨B,hB⟩ := entry_int h d
  intro e
  rw [hB,←point hd prim.inv] at e
  apply live
  funext i
  have K : ‖v i‖ ≤ d*0 := by
    refine recover hd kill le_rfl fun w hw => ?_
    have f : tone w d v 0 = 0 := (hB w).trans ((point hd hw.inv).mp e)
    have R := (tone_eigen hw.pow_eq_one (hw.ne_zero hd.ne') (period kill)).run 0 i
    rw [zero_add,f,mul_zero] at R
    rw [R,norm_zero,mul_zero]
  rw [mul_zero,norm_le_zero_iff] at K
  exact K

end Poles

end
end Shortest.Frequency
