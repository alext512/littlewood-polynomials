import F167.Price

/-! The exact amplitude excludes every positive excess. No extra root is retained. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m f : ℕ → ℕ} {n D s : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ}

namespace Guard
variable (h : Guard m n D)
include h

theorem no_peak (hc : Chain D m f g)
    (hr : Recurs n ((layers D m).map toC) ((fun i => (u i:ℂ))-intSeq g))
    (ht : ∀ i < n, |u i| ≤ tol m n D)
    (hs : s ∈ Icc 1 D) (hu : m s < f s) (hx : Peak D m f s) : False := by
  have he := h.side_lower hc hs hu hr ht
  have hb := side_peak hs hc.ge hx
  have hp : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hs).1
  have hh : 0 ≤ (f s * Real.log s + Real.log (cross m D s) +
        ((f s:ℝ) - m s) * (5 * Real.log D)) +
      (Real.log (ratePow n (f s-1)) + Real.log (tol m n D)) := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [mul_add]
    exact he.trans (add_le_add hb (le_refl _))
  have hl := h.rate_log (l := m s) (j := f s-1) hs (by omega)
    ((Nat.sub_le _ _).trans (hc.le _ hs))
  rw [Nat.cast_sub (show 1 ≤ f s by omega),Nat.cast_one] at hl
  have hn := h.cost_negative hs
  rw [h.log_cost hs] at hn
  linarith only [hh,hl,hn]

theorem rigid (hc : Chain D m f g)
    (hr : Recurs n ((base m).map toC) ((fun i => (u i:ℂ))-intSeq g))
    (ht : ∀ i < n, |u i| ≤ tol m n D) :
    ∀ s ∈ Icc 1 D, f s ≤ m s := by
  intro t ht'
  by_contra hn
  obtain ⟨s,hs,hu,hx⟩ := peak_exists ht' (lt_of_not_ge hn)
  rw [h.product] at hr
  exact h.no_peak hc hr ht hs hu hx

/-- The very same modulus occurs at both ends of Close. -/
theorem closes :
    Close n (base m) (base m) (energy (rankB m) n) (delta m n D) := by
  intro e z hr hn he
  obtain ⟨ht,G,f,heq,hc⟩ := h.extension hr hn he
  refine ⟨fun i hi => (ht i hi).trans h.low,?_⟩
  have hd := layers_dvd (h.rigid hc (hr.complex h.monic heq) ht)
  rw [← h.product] at hd
  have hg := real_kill (drive_kill (Polynomial.map_dvd toC hd) hc.kill)
  have hg' : Recurs n ((base m).map toReal) (Symmetry.liftZ G) :=
    fun i _ => congrFun hg i
  exact (hr.add hg').congr fun i hi => by simp [Symmetry.liftZ,heq i hi]

end Guard

end
end F167
