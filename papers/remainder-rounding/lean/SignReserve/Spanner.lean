import SignReserve.Grid
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SignReserve
open Finset
noncomputable section

variable {r n : ℕ}

def Mat (V : ℕ → ZV r) (B : Fin r → Fin n) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of (fun i j => realCol V (B i) j)

def volume (V : ℕ → ZV r) (B : Fin r → Fin n) := |(Mat V B).det|

/-- A weak local optimum suffices. -/
structure Spanner (V : ℕ → ZV r) (B : Fin r → Fin n) : Prop where
  pos : 0 < volume V B
  swap : ∀ i j, volume V (Function.update B i j) ≤ 2 * volume V B

variable {V : ℕ → ZV r} {B : Fin r → Fin n}

theorem swap_volume (i : Fin r) (j : Fin n) :
    Mat V (Function.update B i j) = (Mat V B).updateRow i (realCol V j) := by
  ext x y
  by_cases e : x = i
  · subst x
    simp [Mat]
  · simp [Mat, Matrix.updateRow, Function.update_of_ne e,e]

theorem Spanner.coefficients (h : Spanner V B) (j : Fin n) :
    ∃ c : Fin r → ℝ, (∀ i, |c i| ≤ 2) ∧
        ∑ i, c i • realCol V (B i) = realCol V j := by
  have det : (Mat V B).det ≠ 0 := abs_pos.mp h.pos
  have ind : LinearIndependent ℝ (fun i : Fin r => (Mat V B) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero det
  obtain ⟨c,e⟩ := basis_expansion ind (realCol V j)
  refine ⟨c,fun i => ?_,e⟩
  have eq := Matrix.det_updateRow_sum (Mat V B) i c
  rw [e,smul_eq_mul] at eq
  have t := h.swap i j
  unfold volume at t
  rw [swap_volume,eq,abs_mul] at t
  exact le_of_mul_le_mul_right t h.pos

/-- An interval representation of total real mass at most r. -/
def Light (V : ℕ → ZV r) (n : ℕ) (x : ZV r) : Prop :=
  ∃ f : ℕ → ℝ, (∑ j ∈ range n, |f j|) ≤ r ∧
    ∑ j ∈ range n, f j • realCol V j = toR x

theorem Spanner.light (h : Spanner V B) {x : ZV r} (small : Light V n x) :
    ∃ c : Fin r → ℝ, (∀ i, |c i| ≤ 2*(r:ℝ)) ∧
      ∑ i, c i • realCol V (B i) = toR x := by
  classical
  obtain ⟨f,hm,eq⟩ := small
  rw [← Fin.sum_univ_eq_sum_range] at hm eq
  choose z hz e using (fun j => h.coefficients j)
  refine ⟨fun i => ∑ j : Fin n, f j * z j i,fun i => ?_,?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin n, 2 * |f j| := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hz j i) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (by norm_num)
  · simp only [Finset.sum_smul,mul_smul]
    rw [sum_comm]
    simp only [← Finset.smul_sum,e,eq]

open Polynomial

def firstSites (s : r ≤ n) : Fin r → Fin n := fun i => ⟨i.val,i.isLt.trans_le s⟩

theorem first_volume {L G : ℤ[X]} {d : ℕ} (g : GcdOf L d G) (s : G.natDegree ≤ n) :
    volume (column G) (firstSites s) = 1 := by
  have id : Mat (column G) (firstSites s) = 1 := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [Mat,firstSites,realCol,toR,init_col g i.isLt]
    · have h : i.val ≠ j.val := fun a => e (Fin.ext a)
      simp [Mat,firstSites,realCol,toR,init_col g i.isLt,Matrix.one_apply,e,h]
  rw [volume,id,Matrix.det_one,abs_one]

theorem fixed_basis {L G : ℤ[X]} {d : ℕ} (g : GcdOf L d G) (s : G.natDegree ≤ n) :
    ∃ B : Fin G.natDegree → Fin n, Spanner (column G) B := by
  classical
  let V := column G
  let t : Finset (Fin G.natDegree → Fin n) := univ
  have non : t.Nonempty := ⟨firstSites s,mem_univ _⟩
  obtain ⟨B,_,high⟩ := t.exists_max_image (volume V) non
  have pos : 0 < volume V B := lt_of_lt_of_le
    (by rw [show V = column G from rfl,first_volume g]; exact zero_lt_one)
    (high (firstSites s) (mem_univ _))
  exact ⟨B,pos,fun i j => (high (Function.update B i j) (mem_univ _)).trans (by linarith)⟩

end
end SignReserve
