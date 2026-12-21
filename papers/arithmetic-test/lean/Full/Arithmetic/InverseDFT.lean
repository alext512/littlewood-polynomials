import Arithmetic.Round

/-! Explicit inverse Fourier interpolation with zeros off the primitive
roots. Conjugate data give a real coefficient polynomial of degree < d. -/
namespace Arithmetic
open Finset Polynomial
open scoped ComplexConjugate
noncomputable section

variable {d n : ℕ} {f : ℂ → ℂ} {z : ℂ} {P : ℝ[X]}

def inverseDFT (d : ℕ) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ w ∈ primitiveRoots d ℂ, C (f w) * window w d

theorem inverseDFT_le (d : ℕ) (f : ℂ → ℂ) :
    (inverseDFT d f).natDegree ≤ d-1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (word_degree d _)

theorem inverseDFT_at (hd : 0 < d) (hz : z^d = 1) (f : ℂ → ℂ) :
    eval z (inverseDFT d f) = if z ∈ primitiveRoots d ℂ then f z else 0 := by
  rw [inverseDFT,eval_finset_sum]
  have ho : ∀ w ∈ primitiveRoots d ℂ, w ≠ z → eval z (C (f w) * window w d) = 0 := by
    intro w hw h
    have hh := (mem_primitiveRoots hd).mp hw
    rw [eval_mul,window_off hh.pow_eq_one (hh.ne_zero hd.ne') hz h.symm,mul_zero]
  split_ifs with h
  · rw [sum_eq_single_of_mem z h ho,eval_mul,eval_C,
      window_at (((mem_primitiveRoots hd).mp h).ne_zero hd.ne') hd,mul_one]
  · exact sum_eq_zero fun w hw => ho w hw (fun e => h (e ▸ hw))

theorem inverseDFT_real (hd : 0 < d)
    (hf : ∀ z, IsPrimitiveRoot z d → conj (f z) = f (conj z)) :
    (inverseDFT d f).map (starRingEnd ℂ) = inverseDFT d f := by
  have hc : ∀ z ∈ primitiveRoots d ℂ, conj z ∈ primitiveRoots d ℂ :=
    fun z hz => (mem_primitiveRoots hd).mpr (((mem_primitiveRoots hd).mp hz).map_of_injective
      (starRingEnd ℂ).injective)
  rw [inverseDFT,Polynomial.map_sum]
  refine sum_bij' (fun z _ => conj z) (fun z _ => conj z) hc hc
    (fun z _ => by simp) (fun z _ => by simp) ?_
  intro z hz
  rw [Polynomial.map_mul,map_C,hf _ ((mem_primitiveRoots hd).mp hz),window,word_map,window]
  simp

theorem inverseDFT_spec (hd : 0 < d) (hf : ∀ z, IsPrimitiveRoot z d → conj (f z) = f (conj z)) :
    ∃ B : ℝ[X], B.natDegree < d ∧ B.map rC = inverseDFT d f := by
  refine ⟨project (inverseDFT d f),(project_degree _).trans_lt
    ((inverseDFT_le _ _).trans_lt (by omega)),?_⟩
  ext i
  have hc := congrArg (·.coeff i) (inverseDFT_real hd hf)
  dsimp only at hc
  rw [coeff_map] at hc
  rw [coeff_map,project_coeff]
  obtain ⟨r,h⟩ := Complex.conj_eq_iff_real.mp hc
  simp [h,rC]

theorem real_conjugate (P : ℝ[X]) (z : ℂ) :
    conj (eval z (P.map rC)) = eval (conj z) (P.map rC) := by
  have he : (starRingEnd ℂ).comp rC = rC := by ext; simp [rC]
  rw [eval_map,eval_map,hom_eval₂,he]

end
end Arithmetic
