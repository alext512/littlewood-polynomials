import LocalXII.LaneBlocks

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
attribute [local irreducible] Finset.univ
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {P : Batch → ℕ}

def control (F : Finset ℕ) (b : Batch) (t : Fin 4) :=
  if t = track b.1 then flipCount F b.1 b.2 else if b.2.val < 21 then 1 else (-1:ℤ)

def paint (F : Finset ℕ) (u : Wire) :=
  control F u.1.1 u.2 * (-mask (u.1.2.val+1))

theorem mask_abs (i : Fin 11) : |mask (i.val+1)| = 1 := by
  have : ∀ j : Fin 11, |mask (j.val+1)| = 1 := by decide
  exact this i

theorem paint_abs (F : Finset ℕ) (u : Wire) : |paint F u| = 1 := by
  rw [paint,abs_mul,abs_neg,mask_abs,mul_one]
  unfold control flipCount
  split_ifs <;> decide

theorem wire_grid {ι : Type} [Fintype ι] (f : (ι × Fin 11) × Fin 4 → ℤ)
    (g : ι → Fin 4 → ℤ) (eq : ∀ i t, ∑ r : Fin 11, f ((i,r),t) = g i t) :
    ∑ v, f v = ∑ i, ∑ t, g i t := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => eq i t

theorem wires (p : Layout P) (h : Lane z) (F : Finset ℕ) :
    ∑ u : Wire, paint F u * z (idx P u) =
      ∑ b : Batch, ∑ t : Fin 4, control F b t * z (slot b.1 t) := by
  apply wire_grid (ι := Batch) (fun u => paint F u * z (idx P u))
    (fun b t => control F b t * z (slot b.1 t))
  intro b t
  simp only [paint,mul_assoc]
  rw [← mul_sum,track_read p h]

theorem signed_row (h : F ⊆ range height) (sm : F.card ≤ 3) (a : Anchor) (z : ℤ → ℤ) :
    (∑ r : Fin 42, ∑ t : Fin 4, control F (a,r) t * z (slot a t)) = 2*need F a * z (aim a) := by
  rw [sum_comm]
  have e (t : Fin 4) :
      ∑ r : Fin 42, control F (a,r) t = if t = track a then 2*need F a else 0 := by
    by_cases q : t = track a
    · simp only [control,q,if_true]
      exact flip_total h sm a
    · simp only [control,q,if_false]
      simpa using compare_sum 21 (by decide)
  simp_rw [← Finset.sum_mul,e]
  simp [ite_mul,slot_track]

theorem painted (p : Layout P) (h : Lane z) (f : F ⊆ range height) (sm : F.card ≤ 3) :
    (∑ u : Wire, paint F u * z (idx P u)) = 2*(∑ j ∈ F, pattern j * z j) := by
  rw [wires p h,Fintype.sum_prod_type]
  have e : (∑ a : Anchor, ∑ r : Fin 42, ∑ t : Fin 4,
      control F (a,r) t * z (slot a t)) = ∑ a : Anchor, 2*need F a * z (aim a) :=
    sum_congr rfl fun a _ => signed_row f sm a z
  rw [e,← demand F h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end Tracks

end Demo

end
end LocalXII
