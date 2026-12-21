import Arithmetic.Early
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The monic recurrence supplies a nonzero annihilator. A generator of
the annihilator ideal divides every stretched recurrence polynomial. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def killIdeal (v : ℕ → ℂ) : Ideal ℂ[X] where
  carrier := {P | drive P v = 0}
  zero_mem' := by change drive 0 v = 0; rw [drive,_root_.map_zero]; rfl
  add_mem' := by
    intro P Q hp hq
    change drive P v = 0 at hp
    change drive Q v = 0 at hq
    change drive (P+Q) v = 0
    rw [drive_add,hp,hq,add_zero]
  smul_mem' := by
    intro A P hp
    change drive P v = 0 at hp
    change drive (A*P) v = 0
    rw [drive_mul,hp,map_zero]

def minimal (v : ℕ → ℂ) : ℂ[X] := Submodule.IsPrincipal.generator (killIdeal v)

theorem minimal_dvd (v : ℕ → ℂ) (P : ℂ[X]) : minimal v ∣ P ↔ drive P v = 0 :=
  (Submodule.IsPrincipal.mem_iff_generator_dvd (killIdeal v)).symm

def intSeq (g : ℕ → ℤ) := fun j => (g j : ℂ)

theorem minimal_int (g : ℕ → ℤ) (A : ℤ[X]) (h : Symmetry.act A g = 0) :
    minimal (intSeq g) ∣ A.map toC := by
  unfold intSeq
  rw [minimal_dvd,drive_act,Symmetry.act_cast,h]
  funext i
  simp

variable {A : ℤ[X]} {P M : ℂ[X]} {D : ℕ} {z : ℂ}

theorem order_small (hp : P ≠ 0) (hd : P.natDegree ≤ D) (hz : z ≠ 0)
    (h : ∀ b ≤ D+1, 0 < b → P.IsRoot (z^b)) :
    orderOf z ∈ Icc 1 D := by
  classical
  let f : Fin (D+1) → ↥P.roots.toFinset := fun i =>
    ⟨z^(i.val+1),Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
      (h _ (by have := i.isLt; omega) (by omega)))⟩
  have hc : Fintype.card ↥P.roots.toFinset < Fintype.card (Fin (D+1)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans_lt ((card_roots' _).trans_lt (by omega))
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  suffices hh : ∃ a b : Fin (D+1), a < b ∧ f a = f b by
    obtain ⟨a,b,hab,heq⟩ := hh
    have hab' : a.val < b.val := hab
    have hv : z^(a.val+1) = z^(b.val+1) := congrArg Subtype.val heq
    have he' : z^(b.val-a.val) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (a.val+1) hz)
      rw [mul_one,← pow_add,show a.val+1+(b.val-a.val)=b.val+1 by omega,hv]
    have ht := orderOf_dvd_of_pow_eq_one he'
    have hb := b.isLt
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht (by omega),
      (Nat.le_of_dvd (by omega) ht).trans (by omega)⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.symm⟩

structure Limited (M : ℂ[X]) (D : ℕ) : Prop where
  ne : M ≠ 0
  degree : M.natDegree ≤ D
  torsion : ∀ z, M.IsRoot z → orderOf z ∈ Icc 1 D

theorem Tiny.limited {B : ℤ[X]} {G : ℕ → ℤ} (h : Tiny B A D)
    (hg : Symmetry.act A G = 0) (hs : ∀ b ≤ D+1, Symmetry.act (expand ℤ b A) G = 0) :
    Limited (minimal (intSeq G)) D := by
  have ha := (h.lead.map toC).ne_zero
  have hd : (A.map toC).natDegree ≤ D := natDegree_map_le.trans h.degree
  have hm := minimal_int G A hg
  refine ⟨ne_zero_of_dvd_ne_zero ha hm,(natDegree_le_of_dvd hm ha).trans hd,?_⟩
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have he := (dvd_iff_isRoot.mpr hz).trans hm
    rw [map_zero,sub_zero,X_dvd_iff,coeff_map] at he
    have hn : A.coeff 0 = 0 := Int.cast_eq_zero.mp he
    have hc := h.cst
    simp [hn] at hc
  apply order_small ha hd hz0
  intro b hb _
  have hx := minimal_int G _ (hs b hb)
  rw [map_expand] at hx
  have hr := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hz).trans hx)
  rwa [IsRoot,expand_eval] at hr

end
end Arithmetic
