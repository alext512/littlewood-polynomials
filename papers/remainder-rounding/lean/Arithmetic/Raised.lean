import Arithmetic.Minimal

/-! Raise the padding to account for every root of a minimal annihilator.
For each strictly raised order some primitive root realizes that maximum. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d D : ℕ} {M : ℂ[X]} {f : ℕ → ℕ} {z : ℂ}

def raised (M : ℂ[X]) (f : ℕ → ℕ) (d : ℕ) :=
  max (f d) ((primitiveRoots d ℂ).sup fun z => rootMultiplicity z M)

theorem raised_ge (M : ℂ[X]) (f : ℕ → ℕ) (d : ℕ) : f d ≤ raised M f d :=
  le_max_left _ _

theorem Limited.raised_le (h : Limited M D) (hf : f d ≤ D) : raised M f d ≤ D := by
  apply max_le hf
  apply Finset.sup_le
  intro w _
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans ((card_roots' M).trans h.degree)

theorem raised_at (hd : 0 < d) (he : f d < raised M f d) :
    ∃ z, IsPrimitiveRoot z d ∧ raised M f d = rootMultiplicity z M := by
  have hn : (primitiveRoots d ℂ).Nonempty :=
    ⟨_,(mem_primitiveRoots hd).mpr (Complex.isPrimitiveRoot_exp d hd.ne')⟩
  obtain ⟨w,hw,hh⟩ := Finset.exists_mem_eq_sup _ hn fun z => rootMultiplicity z M
  refine ⟨w,(mem_primitiveRoots hd).mp hw,?_⟩
  unfold raised at *
  rw [hh] at he ⊢
  omega

theorem layers_root (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d) (f : ℕ → ℕ) :
    (X-C z)^f d ∣ (layers D f).map toC := by
  simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
  exact (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hz.isRoot_cyclotomic (mem_Icc.mp hd).1)) _).trans
    (dvd_prod_of_mem _ hd)

theorem Limited.dvd_raised (h : Limited M D) (f : ℕ → ℕ) :
    M ∣ (layers D (raised M f)).map toC := by
  apply (IsAlgClosed.splits M).dvd_of_roots_le_roots h.ne
  apply Multiset.le_iff_count.mpr
  intro z
  rw [count_roots,count_roots]
  by_cases hz : M.IsRoot z
  · have hd := h.torsion z hz
    have hr := IsPrimitiveRoot.orderOf z
    have hm : z ∈ primitiveRoots (orderOf z) ℂ := (mem_primitiveRoots (mem_Icc.mp hd).1).mpr hr
    have ht : rootMultiplicity z M ≤ raised M f (orderOf z) :=
      le_trans (Finset.le_sup (f := fun z => rootMultiplicity z M) hm) (le_max_right _ _)
    refine ht.trans ?_
    exact (le_rootMultiplicity_iff ((layers_monic _ _).map toC).ne_zero).mpr (layers_root hd hr _)
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

end
end Arithmetic
