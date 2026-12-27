import SignReserve.Baseline
import SignReserve.Strips
open Polynomial
namespace SignReserve
open Finset

abbrev Stencil (d w : ℕ) := Option (Fin (d+1)) × Fin w

def stepOf {d : ℕ} : Option (Fin (d+1)) → ℕ
  | none => 1
  | some i => i.val+1

/-- An array of signed fitting shifts. A shift that does not fit contributes zero. -/
def stencil (f : ℕ → ℤ) (d w : ℕ) (x : Stencil d w) (i : Fin w) : ℤ :=
  let b := stepOf x.1
  let k := x.2.val
  if k+d*b < w then
    if k ≤ i.val then
      if b ∣ i.val-k then f ((i.val-k)/b) else 0
    else 0
  else 0

def localCode {r : ℕ} (f : ℕ → ℤ) (d w : ℕ) (D : DetFn r) (P : FloorFn w (Stencil d w))
    (V : ℕ → ZV r) (q u a : ℕ) (x : ZV r) : ZV w :=
  shrink P (stencil f d w) (baseline D V q u a w x) (bound d w)

noncomputable section

variable {L G : ℤ[X]} {d w q : ℕ}

theorem stencil_card (d w : ℕ) : Fintype.card (Stencil d w) = loss d w := by
  simp only [Stencil,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,loss]

theorem step_pos (x : Option (Fin (d+1))) : 0 < stepOf x := by
  cases x <;> simp [stepOf]

def shiftPoly (L : ℤ[X]) (d w : ℕ) (x : Stencil d w) :=
  if x.2.val + d*stepOf x.1 < w then X^x.2.val * expand ℤ (stepOf x.1) L else 0

theorem shift_read (L : ℤ[X]) (x : Stencil d w) (i : Fin w) :
    (shiftPoly L d w x).coeff i.val = stencil L.coeff d w x i := by
  unfold shiftPoly stencil
  simp only
  split
  · rw [coeff_X_pow_mul',coeff_expand (step_pos _)]
  · exact coeff_zero _

theorem shift_small (h : Signed L d) (x : Stencil d w) (i : Fin w) :
    |(stencil L.coeff d w x i:ℝ)| ≤ 1 := by
  unfold stencil
  simp only
  split_ifs
  · exact h.unit_bound _
  all_goals norm_num

theorem shift_fits (h : Signed L d) (x : Stencil d w) : (shiftPoly L d w x).natDegree < w := by
  unfold shiftPoly
  split
  next ok =>
    refine natDegree_mul_le.trans_lt ?_
    rwa [natDegree_X_pow,natDegree_expand,h.degree]
  next =>
    rw [natDegree_zero]
    exact Fin.pos x.2

theorem shift_zero (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (u a : ℕ) (x : Stencil d w) :
    gridValue (column G) q u a (stencil L.coeff d w x) = 0 := by
  let F := lifts ℝ (shiftPoly L d w x)
  have dvd : lifts ℝ G ∣ F := by
    apply Polynomial.map_dvd
    unfold shiftPoly
    split
    · exact dvd_mul_of_dvd_right (g.all h (step_pos _)) _
    · exact dvd_zero _
  have small : F.natDegree < w := by unfold F; rw [lift_degree]; exact shift_fits h x
  have eq := (grid_kernel g h pr lo u a w F.coeff).mpr (by rw [pack_back small]; exact dvd)
  rw [← Fin.sum_univ_eq_sum_range] at eq
  apply toR_inj
  simp only [gridValue,toR_sum,toR_smul,toR_zero]
  simpa only [F,lift_coeff,shift_read,realCol] using eq

end
end SignReserve
