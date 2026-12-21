import Sw.PoleDiagonal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

theorem extract_response (hd : d ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (prim : IsPrimitiveRoot z d) (hi : i ≤ μ d) (c : Family) :
    extract s μ d i z (expansion s μ c) =
      ∑ j ∈ range (μ d), c d z j * response s μ d i j z := by
  have pd := pos d hd
  simp only [extract,expansion,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem d hd]
  · rw [sum_eq_single_of_mem z ((mem_primitiveRoots pd).mpr prim)]
    · rfl
    intro w hw ne
    exact sum_eq_zero fun j hj => by
      rw [rejected hd pd prim hi hd pd ((mem_primitiveRoots pd).mp hw)
        (mem_range.mp hj) ne,Pi.zero_apply,mul_zero]
  intro e he ne
  refine sum_eq_zero fun w hw => sum_eq_zero fun j hj => ?_
  have h := (mem_primitiveRoots (pos e he)).mp hw
  have nd : w ≠ z := by rintro rfl; exact ne (h.unique prim)
  rw [rejected hd pd prim hi he (pos e he) h (mem_range.mp hj) nd,Pi.zero_apply,mul_zero]

end Poles

end
end Shortest.Frequency
