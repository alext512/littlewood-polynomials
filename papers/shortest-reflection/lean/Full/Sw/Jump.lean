import Sw.PlainPhase
import Symmetry.Powers

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Spectrum

def jump : Module.End ℂ (Seq ℂ) where
  toFun u i := u (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {d n k : ℕ} {u : Seq ℂ} {z : ℂ} {P Q : ℂ[X]} {S : Submodule ℂ (Seq ℂ)}

theorem steps (k : ℕ) (u : Seq ℂ) (i : ℕ) : (jump^k) u i = u (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (jump^k) u (i+1) = _
    rw [ih,Nat.add_right_comm i 1 k,Nat.add_assoc]

theorem agrees (A : ℤ[X]) (u : Seq ℂ) :
    aeval jump (A.map (Int.castRingHom ℂ)) u = act A u := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [Polynomial.map_add,map_add,LinearMap.add_apply,ha,hb,act_add]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,map_mul,map_pow,aeval_X,aeval_C,Module.End.mul_apply,C_mul_X_pow_eq_monomial]
    funext i
    rw [act_mono,Module.algebraMap_end_apply,Pi.smul_apply,steps]
    rfl

def Resolves (S : Submodule ℂ (Seq ℂ)) (P : ℂ[X]) : Prop :=
  ∀ u, aeval jump P u = 0 → u ∈ S

theorem Resolves.product (f : Resolves S P) (g : Resolves S Q) (c : IsCoprime P Q) :
    Resolves S (P*Q) := by
  intro u h
  obtain ⟨A,B,e⟩ := c
  have split : aeval jump (A*P) u + aeval jump (B*Q) u = u := by
    rw [←LinearMap.add_apply,←map_add,e,map_one]; rfl
  rw [←split]
  apply S.add_mem
  · apply g
    rw [←Module.End.mul_apply,←map_mul,show Q*(A*P)=A*(P*Q) by ring,map_mul,Module.End.mul_apply,h,map_zero]
  · apply f
    rw [←Module.End.mul_apply,←map_mul,show P*(B*Q)=B*(P*Q) by ring,map_mul,Module.End.mul_apply,h,map_zero]

theorem resolves_all {ι : Type} (t : Finset ι) (F : ι → ℂ[X])
    (one : ∀ i ∈ t, Resolves S (F i))
    (two : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsCoprime (F i) (F j)) :
    Resolves S (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro u h
    rw [prod_empty,map_one,Module.End.one_apply] at h
    exact h.symm ▸ S.zero_mem
  | @insert i t hi ih =>
    rw [prod_insert hi]
    have a := mem_insert_self i t
    have r (j : ι) (hj : j ∈ t) : j ∈ insert i t := mem_insert_of_mem hj
    exact (one i a).product (ih (fun j hj => one j (r j hj))
      (fun j hj l hl => two j (r j hj) l (r l hl)))
      (IsCoprime.prod_right fun j hj => two i a j (r j hj) (by rintro rfl; contradiction))

end Spectrum

end
end Shortest.Frequency
