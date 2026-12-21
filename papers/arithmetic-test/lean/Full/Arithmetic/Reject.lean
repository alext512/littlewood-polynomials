import Arithmetic.Body

/-! Reject a fixed admissible class by a strict support inequality.
For a rational radius even the separating coefficients may be rational. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d n : ℕ} {P V : ℤ[X]} {c : ℝ} {a : ℚ}

theorem feasible_iff_body (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool)
    (G : ℤ[X]) (c : ℝ) :
    Feasible n r P V G c ↔ Admissible n r P V G ∧
      Body.target (rhs (P*V) (P*G)) ∈ Body.body (Body.col (matrix n (P*V))) univ c := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨fun j => w j,Body.mem_cube.mpr fun j => hw _ j.isLt,?_⟩
    exact funext fun i => (Body.output_apply _ _ _ i).trans ((matrix_iff (hp.mul hv)).mp he i)
  · rintro ⟨x,hx,he⟩
    let w : ℕ → ℝ := fun j => if hj : j < n then x ⟨j,hj⟩ else 0
    refine ⟨w,fun j hj => ?_,(matrix_iff (hp.mul hv)).mpr ?_⟩
    · simpa only [w,dif_pos hj] using Body.mem_cube.mp hx ⟨j,hj⟩
    · intro i
      simpa only [w,dif_pos,Fin.isLt,Fin.eta,Body.output_apply,Body.col,Body.target] using
        congrFun he i

theorem fixed_rejection (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool)
    (G : ℤ[X]) (hc : 0 ≤ c) :
    ¬Feasible n r P V G c ↔ ¬Admissible n r P V G ∨
       ∃ L : Body.Form (P*V).natDegree,
         c * ∑ j, |L (Body.col (matrix n (P*V)) j)| < L (Body.target (rhs (P*V) (P*G))) := by
  rw [feasible_iff_body hp hv,not_and_or,Body.reject_iff hc]

namespace Body

def dot (u : Vector d) : Form d := ∑ i, u i • ContinuousLinearMap.proj i

theorem dot_apply (u x : Vector d) : dot u x = ∑ i, u i*x i := by
  simp [dot,ContinuousLinearMap.sum_apply]

theorem dot_surj (L : Form d) : ∃ u, dot u = L := by
  refine ⟨fun i => L (Pi.single i 1),?_⟩
  ext x
  rw [dot_apply]
  have h : ∑ i, x i • (Pi.single i 1 : Vector d) = x := by
    funext j
    simp [sum_apply,Pi.single_apply,mul_ite]
  nth_rw 2 [← h]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem rational_separator (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (ha : 0 ≤ a) :
    target b ∉ body (col A) univ (a:ℝ) ↔
      ∃ u : Fin d → ℚ, a * ∑ j, |∑ i, u i * (A j i:ℚ)| < ∑ i, u i * (b i:ℚ) := by
  rw [reject_iff (by exact_mod_cast ha : (0:ℝ) ≤ a)]
  let S := {u : Vector d | (a:ℝ) * ∑ j, |dot u (col A j)| < dot u (target b)}
  have hq : ∀ u : Fin d → ℚ, (fun i => (u i:ℝ)) ∈ S ↔
      a * ∑ j, |∑ i, u i * (A j i:ℚ)| < ∑ i, u i * (b i:ℚ) := by
    intro u
    simp only [S,Set.mem_setOf_eq,dot_apply,col,target]
    norm_cast
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨u,rfl⟩ := dot_surj L
    have ho : IsOpen S := by
      simp only [S,dot_apply]
      apply isOpen_lt <;> fun_prop
    have hd : DenseRange (fun (v : Fin d → ℚ) i => (v i:ℝ)) :=
      DenseRange.piMap (f := fun _ : Fin d => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast
    obtain ⟨v,hv⟩ := hd.exists_mem_open ho ⟨u,hL⟩
    exact ⟨v,(hq v).mp hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨dot (fun i => u i),(hq u).mpr hu⟩

end Body

theorem reject_certificate (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool)
    (G : ℤ[X]) (ha : 0 ≤ a) :
    ¬Feasible n r P V G (a:ℝ) ↔ ¬Admissible n r P V G ∨
       ∃ u : Fin (P*V).natDegree → ℚ, a * ∑ j, |∑ i, u i * (matrix n (P*V) j i:ℚ)| <
          ∑ i, u i * (rhs (P*V) (P*G) i:ℚ) := by
  rw [feasible_iff_body hp hv,not_and_or,Body.rational_separator _ _ ha]

end
end Arithmetic
