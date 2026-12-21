import Arithmetic.ConditionMotion

/-! Composition and exact factorization of conditional averages. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

variable {J L M p : ℕ} {u : ℕ → ℝ} {s t : Finset ℕ}

theorem gcd_period {α : Type} {f : ℕ → α} (hl : Function.Periodic f L)
    (hm : Function.Periodic f M) : Function.Periodic f (L.gcd M) := by
  induction L, M using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hl
    intro i
    rw [← repeats hl (dvd_mul_right m (n/m)) (i+n%m),add_assoc,Nat.mod_add_div,hm i]

theorem project_fixed (hu : Function.Periodic u L) (hp : 0 < J) (hl : L ∣ M) :
    projectRow J M u = u := by
  funext r
  have he (d : ℕ) : u (r+d*M) = u r := repeats hu (hl.trans (dvd_mul_left M d)) r
  simp only [projectRow,he,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne' : (J:ℝ) ≠ 0)]

theorem project_nested (hu : Function.Periodic u J) (hj : 0 < J) (hl : L ∣ M) :
    projectRow J L (projectRow J M u) = projectRow J L u := by
  rw [project_comm,project_fixed (project_periodic hu L) hj hl]

theorem project_gcd (hu : Function.Periodic u J) (hj : 0 < J) (hl : L ∣ J) (hm : M ∣ J) :
    projectRow J L (projectRow J M u) = projectRow J (L.gcd M) u := by
  have h₁ := repeats (project_periodic hu M) hm
  have h₂ : Function.Periodic (projectRow J L (projectRow J M u)) M := by
    rw [project_comm]
    exact project_periodic (repeats (project_periodic hu L) hl) M
  have h := gcd_period (project_periodic h₁ L) h₂
  rw [← project_fixed h hj dvd_rfl,project_nested h₁ hj (Nat.gcd_dvd_left L M),
    project_nested hu hj (Nat.gcd_dvd_right L M)]

theorem lcm_erase_dvd (s : Finset ℕ) (p : ℕ) : s.lcm id ∣ p * (s.erase p).lcm id := by
  apply Finset.lcm_dvd
  intro i hi
  by_cases he : i = p
  · rw [he,id]
    exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_right (dvd_lcm (f:=id) (mem_erase.mpr ⟨he,hi⟩)) _

theorem lcm_lone (hs : ∀ d ∈ s, IsPrimePow d) (hp : Lone p s) :
    s.lcm id = p * (s.erase p).lcm id := by
  have hc := hp.prime.coprime_iff_not_dvd.mpr
    (hp.avoids hs (erase_subset p s) (not_mem_erase _ _))
  exact Nat.dvd_antisymm (lcm_erase_dvd _ _)
    (hc.mul_dvd_of_dvd_of_dvd (dvd_lcm (f:=id) hp.mem) (lcm_mono (erase_subset _ _)))

theorem gcd_lone (hs : ∀ d ∈ s, IsPrimePow d) (ht : t ⊆ s) (hp : Lone p s) :
    (t.lcm id).gcd ((s.erase p).lcm id) = (t.erase p).lcm id := by
  have hc := hp.prime.coprime_iff_not_dvd.mpr
    (hp.avoids hs (erase_subset p s) (not_mem_erase _ _))
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (lcm_mono (erase_subset _ _))
    (lcm_mono (erase_subset_erase p ht)))
  exact (hc.of_dvd_right (Nat.gcd_dvd_right (t.lcm id) _)).symm.dvd_of_dvd_mul_left
    ((Nat.gcd_dvd_left _ _).trans (lcm_erase_dvd _ _))

theorem project_prime (hs : ∀ d ∈ s, IsPrimePow d) (hp : Lone p s)
    (hu : Function.Periodic u (s.lcm id)) (r : ℕ) :
    projectRow (s.lcm id) ((s.erase p).lcm id) u r =
      mean p (fun d => u (r+d*(s.erase p).lcm id)) := by
  have hh : Function.Periodic (fun d => u (r+d*(s.erase p).lcm id)) p := by
    intro d
    dsimp only
    rw [add_mul,← add_assoc,← lcm_lone hs hp,hu _]
  exact mean_reduce hh (dvd_lcm (f:=id) hp.mem) (lcm_pos hs)

theorem spread_triangle (J : ℕ) (u v w : ℕ → ℝ) :
    spread J u w ≤ spread J u v + spread J v w := by
  rw [spread_eq,spread_eq,spread_eq,← add_div]
  exact div_le_div_of_nonneg_right (distance_triangle _ _ _ _) (Nat.cast_nonneg _)

theorem telescope (hs : ∀ d ∈ s, IsPrimePow d) (hu : Function.Periodic u (s.lcm id))
    (ht : ∀ p ∈ t, Lone p s) :
    spread (s.lcm id) u (projectRow (s.lcm id) ((s \ t).lcm id) u) ≤
      ∑ p ∈ t, spread (s.lcm id) u (projectRow (s.lcm id) ((s.erase p).lcm id) u) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [sdiff_empty,project_fixed hu (lcm_pos hs) dvd_rfl]
    simp [spread,mean]
  | @insert p t hp ih =>
    have h₀ := ht p (mem_insert_self _ _)
    have h₁ := ih (fun q hq => ht q (mem_insert_of_mem hq))
    have h₂ := project_periodic hu ((s.erase p).lcm id)
    have hd := lcm_mono (f:=id) (erase_subset p s)
    have hw := project_contract hu (repeats h₂ hd) (lcm_pos hs) ((s \ t).lcm id)
    rw [project_gcd hu (lcm_pos hs) (lcm_mono sdiff_subset) hd,
      gcd_lone hs sdiff_subset h₀,← sdiff_insert] at hw
    rw [sum_insert hp,add_comm]
    exact (spread_triangle _ _ _ _).trans (add_le_add h₁ hw)

end
end Arithmetic.ContinuousTime
