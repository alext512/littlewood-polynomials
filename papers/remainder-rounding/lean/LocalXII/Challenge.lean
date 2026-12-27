import LocalXII.LaneRule

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

abbrev Anchor := Fin 31 × Fin 3
abbrev Batch := Anchor × Fin 42
abbrev Item := Batch × Fin 11
abbrev Wire := Item × Fin 4

def height := 4 * 13^30
def aim (a : Anchor) := place a.1.val a.2.val

def need (F : Finset ℕ) (a : Anchor) :=
  ∑ j ∈ F, pattern j * entry 30 j a.1.val a.2.val

theorem anchor_span (h : Lane z) (j : ℕ) :
    ∑ a : Anchor, entry 30 j a.1.val a.2.val * z (aim a) = z j := by
  rw [Fintype.sum_prod_type,← lane_out h j 30]
  conv_rhs =>
    rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a => entry 30 j i.val a * z (place i.val a)) 3

theorem demand (F : Finset ℕ) (h : Lane z) :
    ∑ a : Anchor, need F a * z (aim a) = ∑ j ∈ F, pattern j * z j := by
  simp only [need,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,anchor_span h]

theorem pat_abs (j : ℕ) : |pattern j| = 1 := by unfold pattern; split <;> decide

theorem safe (h : F ⊆ range height) (sm : F.card ≤ 3) (a : Anchor) :
    |need F a| ≤ 18 := by
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  refine le_trans (b:=∑ _j ∈ F, (6:ℤ)) (sum_le_sum (fun j hj => ?_)) ?_
  · rw [abs_mul,pat_abs,one_mul]
    apply entry_limit (by omega)
    have p := mem_range.mp (h hj)
    unfold height at p
    exact_mod_cast p
  · rw [sum_const,nsmul_eq_mul]
    omega

def flipCount (F : Finset ℕ) (a : Anchor) (r : Fin 42) :=
  if (r.val:ℤ) < 21+need F a then (1:ℤ) else -1

theorem compare_sum (t : ℕ) (ht : t ≤ 42) :
    (∑ r : Fin 42, if r.val < t then (1:ℤ) else -1) = 2*t-42 := by
  let f (i : ℕ) := if i < t then (1:ℤ) else -1
  change (∑ i : Fin 42, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have e : range 42 = range t ∪ Ico t 42 := by
    ext i
    simp only [mem_union,mem_range,mem_Ico]
    omega
  have dis : Disjoint (range t) (Ico t 42) := by
    exact disjoint_left.mpr fun i a b => not_le.mpr (mem_range.mp a) (mem_Ico.mp b).1
  have l : ∑ i ∈ range t, f i = ∑ _i ∈ range t, (1:ℤ) :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have r : ∑ i ∈ Ico t 42, f i = ∑ _i ∈ Ico t 42, (-1:ℤ) :=
    sum_congr rfl fun i hi => if_neg (not_lt.mpr (mem_Ico.mp hi).1)
  rw [e,sum_union dis,l,r]
  simp [Nat.card_Ico]
  omega

theorem flip_total (h : F ⊆ range height) (sm : F.card ≤ 3) (a : Anchor) :
    ∑ r : Fin 42, flipCount F a r = 2*need F a := by
  have m := abs_le.mp (safe h sm a)
  let t := (21+need F a).toNat
  have le : t ≤ 42 := by unfold t; omega
  have e : ∑ r : Fin 42, flipCount F a r = ∑ r : Fin 42, if r.val < t then (1:ℤ) else -1 := by
    refine sum_congr rfl fun r _ => ?_
    unfold flipCount t
    split_ifs <;> omega
  rw [e,compare_sum _ le]
  unfold t
  omega

end Tracks

end Demo

end
end LocalXII
