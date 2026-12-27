import LocalXII.NetProduct
import Mathlib.Algebra.Polynomial.Roots

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

def node (j : ℕ) := (j:ℂ)^2

theorem node_injective : Function.Injective node := by
  intro i j h
  have e : i^2 = j^2 := by exact_mod_cast (show (i:ℂ)^2 = (j:ℂ)^2 from h)
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) e

def shape (d j : ℕ) : ℂ[X] :=
  ∏ k ∈ (range d).erase j, (X-C (node k)) * C ((node j-node k)⁻¹)

theorem shape_eval (z : ℂ) (d j : ℕ) :
    eval z (shape d j) = ∏ k ∈ (range d).erase j, (z-node k)/(node j-node k) := by
  simp only [shape,eval_prod,eval_mul,eval_sub,eval_X,eval_C,div_eq_mul_inv]

theorem shape_one (d j : ℕ) : eval (node j) (shape d j) = 1 := by
  rw [shape_eval]
  exact prod_eq_one fun k hk =>
    div_self (sub_ne_zero.mpr (node_injective.ne (mem_erase.mp hk).1.symm))

theorem shape_zero (hi : i < d) (hj : i ≠ j) : eval (node i) (shape d j) = 0 := by
  rw [shape_eval]
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_range.mpr hi⟩) (by simp)

theorem shape_size (mem : j ∈ range d) : (shape d j).natDegree ≤ d-1 := by
  rw [shape]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (range d).erase j, 1 := by
      exact sum_le_sum (fun k _ => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _))
    _ = _ := by simp [card_erase_of_mem mem]

theorem interpolate (deg : p.natDegree < d) :
    p = ∑ j ∈ range d, C (eval (node j) p)*shape d j := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=fun i : Fin d => node i.val) (node_injective.comp Fin.val_injective)
  · intro i
    dsimp only
    rw [eval_sub,eval_finset_sum,sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
    · rw [eval_mul,eval_C,shape_one,mul_one,sub_self]
    · intro j _ hj
      rw [eval_mul,shape_zero i.isLt hj.symm,mul_zero]
  · rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt deg ?_)
    apply lt_of_le_of_lt _ (show d-1 < d by omega)
    exact natDegree_sum_le_of_forall_le _ _ (fun j hj => (natDegree_C_mul_le _ _).trans (shape_size hj))

end Sampling

end
end LocalXII
