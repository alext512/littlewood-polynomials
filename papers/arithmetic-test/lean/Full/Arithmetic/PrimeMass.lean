import Arithmetic.Divisors
import Mathlib.NumberTheory.VonMangoldt

/-! A logarithmic weight bookkeeping lemma. Several powers of one prime
cost only the logarithm of the largest of them. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

def mass (s : Finset ℕ) : ℝ := ∑ d ∈ s, Λ d

variable {s t : Finset ℕ} {n a b : ℕ}

theorem mass_mono (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem mass_filter (s : Finset ℕ) : mass (s.filter IsPrimePow) = mass s := by
  apply sum_subset (filter_subset _ _)
  intro d hd h
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hp => h (mem_filter.mpr ⟨hd,hp⟩)

theorem mass_le_log (hn : 0 < n) (h : ∀ d ∈ s, IsPrimePow d → d ∣ n) :
    mass s ≤ Real.log (n : ℝ) := by
  rw [← mass_filter,← ArithmeticFunction.vonMangoldt_sum]
  apply mass_mono
  intro d hd
  obtain ⟨hd,hp⟩ := mem_filter.mp hd
  exact Nat.mem_divisors.mpr ⟨h d hd hp, hn.ne'⟩

theorem power_dvd_of_le (ha : IsPrimePow a) (hb : IsPrimePow b)
    (he : a.minFac = b.minFac) (hab : a ≤ b) : a ∣ b := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases ha
  obtain ⟨q,j,hq,rfl⟩ := power_cases hb
  rw [minFac_pow_succ hp,minFac_pow_succ hq] at he
  subst q
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp hab)

theorem mass_base_le_log (hn : 0 < n) (h : ∀ d ∈ s, d ≤ n) (p : ℕ) :
    mass (s.filter fun d => d.minFac = p) ≤ Real.log (n : ℝ) := by
  rw [← mass_filter]
  let t := (s.filter fun d => d.minFac = p).filter IsPrimePow
  change mass t ≤ _
  by_cases hne : t.Nonempty
  · obtain ⟨e,he,hmax⟩ := exists_max_image t id hne
    obtain ⟨hs,hep,hpow⟩ : e ∈ s ∧ e.minFac = p ∧ IsPrimePow e := by
      simpa only [t,mem_filter,and_assoc] using he
    refine le_trans (mass_le_log hpow.pos ?_) (Real.log_le_log
      (by exact_mod_cast hpow.pos) (by exact_mod_cast h e hs))
    intro d hd hdp
    have eq := (mem_filter.mp (mem_filter.mp hd).1).2
    exact power_dvd_of_le hdp hpow (eq.trans hep.symm) (hmax _ hd)
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simpa [mass] using Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)

theorem mass_small_le (hn : 0 < n) (h : ∀ d ∈ s, d ≤ n) (u : ℕ) :
    mass (s.filter fun d => d.minFac < u) ≤ (u : ℝ) * Real.log (n : ℝ) := by
  let t := s.filter fun d => d.minFac < u
  have he : ∀ d ∈ t, d.minFac ∈ range u := fun _ hd => mem_range.mpr (mem_filter.mp hd).2
  change mass t ≤ _
  unfold mass
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ _p ∈ range u, Real.log (n : ℝ) := by
      apply sum_le_sum
      exact fun p _ => mass_base_le_log hn (fun d hd => h d (mem_filter.mp hd).1) p
    _ = _ := by simp

theorem mass_split (s : Finset ℕ) (u : ℕ) :
    mass s = mass (s.filter fun d => d.minFac < u) +
             mass (s.filter fun d => u ≤ d.minFac) := by
  simpa only [mass,not_lt] using
    (sum_filter_add_sum_filter_not s (fun d => d.minFac < u) (fun d => Λ d)).symm

end
end Arithmetic
