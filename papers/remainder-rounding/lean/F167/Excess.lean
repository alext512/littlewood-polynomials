import F167.Weights

/-! Maximizing totient times excess gives the exact 5 log D cost in (6). -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m f : ℕ → ℕ} {s D : ℕ}

/-- Only the excess, not the prescribed multiplicity, enters the maximum. -/
def excess (m f : ℕ → ℕ) (s : ℕ) := f s - m s

def Peak (D : ℕ) (m f : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ t ∈ Icc 1 D, heft (excess m f) t ≤ heft (excess m f) s

theorem peak_exists {t : ℕ} (ht : t ∈ Icc 1 D) (hu : m t < f t) :
    ∃ s ∈ Icc 1 D, m s < f s ∧ Peak D m f s := by
  obtain ⟨s,hs,hmax⟩ := exists_max_image (Icc 1 D) (heft (excess m f)) ⟨t,ht⟩
  refine ⟨s,hs,?_,hmax⟩
  have he : 0 < excess m f t := Nat.sub_pos_of_lt hu
  have hv : 0 < t.totient := Nat.totient_pos.mpr (mem_Icc.mp ht).1
  have hp : 0 < heft (excess m f) t := by unfold heft; positivity
  by_contra hn
  have hz : excess m f s = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hn)
  have := hp.trans_le (hmax t ht)
  simp [heft,hz] at this

theorem peak_row (hs : s ∈ Icc 1 D) (hm : ∀ t ∈ Icc 1 D, m t ≤ f t)
    (hx : Peak D m f s) :
    row (Icc 1 D) s f ≤
      row (Icc 1 D) s m + 5 * Real.log D * heft (excess m f) s := by
  have h := edge_five hs (Subset.refl (Icc 1 D))
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h (heft_nonneg _ _)))
  rw [row,row,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have he : heft f t = heft m t + heft (excess m f) t := by
    rw [heft,heft,heft,excess,Nat.cast_sub (hm t ht)]
    ring
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (hx t ht)) (edge_nonneg _ _)

theorem side_row (hs : s ∈ Icc 1 D) (f : ℕ → ℕ) :
    Real.log (sideNorm D s f) ≤ heft f s * Real.log s + row (Icc 1 D) s f := by
  refine (log_side hs f).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [heft,mul_assoc]
  · have hh : row ((Icc 1 D).erase s) s f ≤ row (Icc 1 D) s f :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ =>
        mul_nonneg (edge_nonneg _ _) (heft_nonneg _ _)
    refine le_trans (le_of_eq ?_) hh
    exact sum_congr rfl fun t ht =>
      (edge_mul (mem_Icc.mp (mem_of_mem_erase ht)).1 s f).symm

theorem side_peak (hs : s ∈ Icc 1 D) (hm : ∀ t ∈ Icc 1 D, m t ≤ f t)
    (hx : Peak D m f s) :
    Real.log (sideNorm D s f) ≤ s.totient *
      (f s * Real.log s + Real.log (cross m D s) +
        ((f s:ℝ) - m s) * (5 * Real.log D)) := by
  have ha := peak_row hs hm hx
  have hb := baseline m D (mem_Icc.mp hs).1
  have hc := side_row hs f
  rw [heft,excess,Nat.cast_sub (hm s hs)] at ha
  rw [heft] at hc
  linarith only [ha,hb,hc]

end
end F167
