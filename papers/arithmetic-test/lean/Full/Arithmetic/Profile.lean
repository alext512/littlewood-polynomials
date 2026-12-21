import Arithmetic.Pad

/-! A common polynomial format for the padding, the strengthened table and
the minimal annihilator with multiplicities raised at each order. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k d D : ℕ} {a : ℝ} {s : Finset ℕ} {f g : ℕ → ℕ}

def layers (D : ℕ) (f : ℕ → ℕ) : ℤ[X] := ∏ d ∈ Icc 1 D, cyclotomic d ℤ ^ f d

def padding (m k : ℕ) (s : Finset ℕ) (d : ℕ) :=
  if d = 1 then k+1 else if d ∈ s then mult m k d+1 else 0

theorem layers_monic (D : ℕ) (f : ℕ → ℕ) : (layers D f).Monic :=
  monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _

theorem layers_dvd (h : ∀ i ∈ Icc 1 D, f i ≤ g i) : layers D f ∣ layers D g :=
  prod_dvd_prod_of_dvd _ _ fun i hi => pow_dvd_pow _ (h i hi)

theorem padding_le (m k : ℕ) (s : Finset ℕ) (d : ℕ) : padding m k s d ≤ k+1 := by
  unfold padding
  split_ifs <;> have := mult_le m k d <;> omega

theorem layers_eq (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hD : m^5 ≤ D) :
    layers D (padding m k s) = (X-1) * pad m k s := by
  have hg := hm.1
  have he : insert 1 s ⊆ Icc 1 D := by
    refine insert_subset (mem_Icc.mpr ⟨le_rfl,(one_le_pow₀ (by omega)).trans hD⟩) ?_
    exact (size_sub hg hm.2.1 hk ht).trans (Icc_subset_Icc le_rfl hD)
  have h1 : 1 ∉ s := fun hi => (powers_primePow (ht hi)).ne_one rfl
  rw [layers,← prod_subset he,prod_insert h1,cyclotomic_one,
    show padding m k s 1 = k+1 by simp [padding],pow_succ',
    pad_eq hm hk ha hs ht,← mul_assoc,productPoly]
  · congr 1
    exact prod_congr rfl fun i hi => by simp [padding,hi,(powers_primePow (ht hi)).ne_one]
  · intro i _ hi
    simp only [mem_insert,not_or] at hi
    simp [padding,hi.1,hi.2]

theorem layers_base (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hD : m^5 ≤ D) : layers D (padding m k (retained m k a)) = basePoly m k a :=
  layers_eq hm hk ha (Subset.refl _) (retained_sub_extra (by have := hm.1; omega) ha.1) hD

theorem layers_strong (hm : Room m) (hk : k ≤ cap m) (hD : m^5 ≤ D) :
    layers D (padding m k (extra m k)) = strongPoly m k :=
  have hg : 2 ≤ m := by have := hm.1; omega
  layers_eq hm hk (a := eps m) ⟨le_rfl,(eps_le hg).trans (by norm_num)⟩
    (retained_sub_extra hg le_rfl) (Subset.refl _) hD

end
end Arithmetic
