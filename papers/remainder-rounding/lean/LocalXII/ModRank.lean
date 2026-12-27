import LocalXII.ModSpan
import LocalXII.ColumnCut

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Modular
variable {b j i : ℕ} {P Q : F[X]}

theorem in_rows :
    P ∈ rows ↔ P.natDegree < 144 ∧ core ∣ P := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x e =>
      obtain ⟨b,j,p,_,l,rfl⟩ := e
      refine ⟨natDegree_mul_le.trans_lt ?_,dvd_mul_of_dvd_right (factor _) _⟩
      rwa [natDegree_X_pow,natDegree_expand,source_degree]
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨natDegree_add_le _ _ |>.trans_lt (max_lt hx.1 hy.1),dvd_add hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [← C_mul']
      exact ⟨natDegree_mul_le.trans_lt (by simpa using hx.1),dvd_mul_of_dvd_right hx.2 _⟩
  · rintro ⟨low,K,rfl⟩
    by_cases z : K = 0
    · simp [z]
    rw [natDegree_mul core_ne z,core_degree] at low
    rw [mul_comm]
    exact all_small K (by omega)

def insertPoly (n : ℕ) (u : Fin n → F) : F[X] :=
  pack n fun i => if h : i < n then u ⟨i,h⟩ else 0

def output (n : ℕ) : F[X] →ₗ[F] (Fin n → F) where
  toFun P i := P.coeff i
  map_add' P Q := by ext; simp
  map_smul' a P := by ext; simp

theorem insert_output {w : ℕ} (low : P.natDegree < w) :
    insertPoly w (output w P) = P := by
  apply Eq.trans _ (pack_back low)
  unfold insertPoly pack
  apply sum_congr rfl
  intro i hi
  simp only [dif_pos (mem_range.mp hi)]
  rfl

theorem output_insert {w : ℕ} (u : Fin w → F) :
    output w (insertPoly w u) = u := by
  funext i
  change (insertPoly w u).coeff i = _
  rw [insertPoly,pack_coeff _ i.isLt,dif_pos i.isLt]

def mulCore : (Fin 141 → F) →ₗ[F] F[X] where
  toFun u := insertPoly 141 u * core
  map_add' u v := by
    have e : insertPoly 141 (u+v) = insertPoly 141 u + insertPoly 141 v := by
      ext i
      simp only [insertPoly,coeff_add,Compression.site]
      split <;> simp
    rw [e,add_mul]
  map_smul' a u := by
    have e : insertPoly 141 (a • u) = a • insertPoly 141 u := by
      ext i
      simp only [insertPoly,coeff_smul,Compression.site]
      split <;> simp
    rw [e,smul_mul_assoc]
    rfl

theorem span_core : rows = LinearMap.range mulCore := by
  ext P
  constructor
  · intro p
    obtain ⟨low,K,rfl⟩ := in_rows.mp p
    by_cases z : K = 0
    · simp [z]
    rw [natDegree_mul core_ne z,core_degree] at low
    refine ⟨output 141 K,?_⟩
    change insertPoly 141 (output 141 K)*core = _
    rw [insert_output (by omega : K.natDegree < 141),mul_comm]
  · rintro ⟨u,rfl⟩
    exact all_small (insertPoly 141 u) (pack_width (by decide) _)

theorem inj : Function.Injective mulCore := by
  intro u v e
  have t := mul_right_cancel₀ core_ne (show insertPoly 141 u * core = insertPoly 141 v * core from e)
  exact (output_insert u).symm.trans ((congrArg (output 141) t).trans (output_insert v))

theorem rank : Module.finrank F rows = 141 := by
  rw [span_core,LinearMap.finrank_range_of_inj inj]
  simp

end Modular

end Demo

end
end LocalXII
