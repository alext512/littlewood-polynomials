import Sw.OrbitPrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem constant (pd : 0 < d) (A : ℤ[X]) :
    (remainder d A).map (Int.castRingHom ℂ) = C (value d A) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (primitiveRoots d ℂ)
  · intro ζ hζ
    rw [eval_sub,eval_C,sub_eq_zero,eval_map]
    exact remainder_at pd ((mem_primitiveRoots pd).mp hζ) A
  · have nz : phi d ≠ 1 := by
      intro h
      have e := natDegree_cyclotomic d ℤ
      unfold phi at h
      rw [h,natDegree_one] at e
      exact (Nat.totient_pos.mpr pd).ne' e.symm
    rw [natDegree_sub_C,IsPrimitiveRoot.card_primitiveRoots (Complex.isPrimitiveRoot_exp d pd.ne')]
    apply lt_of_le_of_lt natDegree_map_le
    exact (natDegree_modByMonic_lt _ (cyclotomic.monic d ℤ) nz).trans_eq (natDegree_cyclotomic d ℤ)

theorem integer (pd : 0 < d) (A : ℤ[X]) : ∃ z : ℤ, value d A = z := by
  refine ⟨(remainder d A).coeff 0,?_⟩
  have g := congrArg (fun P : ℂ[X] => P.coeff 0) (constant pd A)
  simpa only [coeff_map,coeff_C_zero,Int.coe_castRingHom] using g.symm

def size (d : ℕ) (A : ℤ[X]) := ‖value d A‖

theorem lower (pd : 0 < d) (live : ¬ phi d ∣ A) : 1 ≤ size d A := by
  have ne : value d A ≠ 0 := prod_ne_zero_iff.mpr fun ζ h =>
    mt (point pd ((mem_primitiveRoots pd).mp h)).mpr live
  obtain ⟨z,e⟩ := integer pd A
  rw [size,e]
  rw [e] at ne
  have z0 : z ≠ 0 := by exact_mod_cast ne
  simpa only [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs] using (show (1:ℝ) ≤ z.natAbs by exact_mod_cast Int.natAbs_pos.mpr z0)

end Conjugates

end
end Shortest.Frequency
