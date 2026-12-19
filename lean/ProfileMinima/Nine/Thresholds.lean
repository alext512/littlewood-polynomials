import Nine.Formula
import Nine.Interpretation

namespace Nine
open Finset

/-! The exact finite contribution at P = 9.
No estimate comparing other resolutions or actual length thresholds enters. -/

variable {k n : ℕ} {c : Column}

theorem per_residue (hk : 6 ≤ k) (hn : n%2 = 0) (m : member c (res n)) (reflect : Bool) :
    IsLeast (objectives k n reflect first) (firstFormula k (C (idx k) c)) ∧
    (relevant (idx k) → IsLeast (objectives k n reflect mass) (massFormula k (D c))) := by
  obtain ⟨a,b⟩ := minima (steps k) (idx k) m reflect
  rw [← cost_equiv _ _ hn reflect (f := first) rotate_first, first_expanded,parsed hk] at a
  refine ⟨a,fun e => ?_⟩
  have t := b e
  rwa [← cost_equiv _ _ hn reflect (f := mass) rotate_mass,
    mass_expanded _ (relevant_odd e),parsed hk] at t

theorem attained (hk : 6 ≤ k) (hn : n%2 = 0) (reflect : Bool) :
    (∃ a, IsLeast (objectives k n reflect first) a) ∧
    (∃ a, IsLeast (objectives k n reflect mass) a) := by
  have h := all_costs (steps k) (idx k) hn reflect
  rwa [parsed hk] at h

theorem A9 (hk : 6 ≤ k) (reflect : Bool) :
    IsGreatest (localMinima k reflect first) (leading k + 3*worst (idx k)*3^(k/6)) := by
  have h := maximum_first (steps k) (idx k) reflect
  rwa [← maxima_equiv _ _ reflect (f := first) rotate_first,first_expanded,parsed hk] at h

theorem B9 (hk : 6 ≤ k) (q : relevant (idx k)) (reflect : Bool) :
    IsGreatest (localMinima k reflect mass) (2*(3:ℤ)^(k/2) + 2*3^(k/6)) := by
  have h := maximum_mass (steps k) q reflect
  rwa [← maxima_equiv _ _ reflect (f := mass) rotate_mass,
    mass_expanded _ (relevant_odd q),parsed hk,mass_six hk] at h

theorem finite_terms (hk : 6 ≤ k) (reflect : Bool) :
    (∀ n, n%2 = 0 →
      (∃ a, IsLeast (objectives k n reflect first) a) ∧
      (∃ a, IsLeast (objectives k n reflect mass) a)) ∧
    IsGreatest (localMinima k reflect first) (leading k + 3*worst (idx k)*3^(k/6)) ∧
    ((∃ a : ℕ, k+1 = 2^a) →
      IsGreatest (localMinima k reflect mass) (2*(3:ℤ)^((k-1)/2) + 2*3^(k/6))) := by
  refine ⟨fun _ h => attained hk h reflect,A9 hk reflect,fun e => ?_⟩
  have q := special_case hk e
  have h := B9 hk q reflect
  have t := relevant_odd q
  change k%6%2 = 1 at t
  rwa [show (k-1)/2 = k/2 by omega]

end Nine
