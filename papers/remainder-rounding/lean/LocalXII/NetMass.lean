import LocalXII.NetRatio
import SignReserve.Column
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {l : ℕ} {a : ℝ} {Y : Fin l → RV r} {v : RV r}
def mass (l : ℕ) (a : ℝ) : Set (RV l) := {u | ∑ i, |u i| ≤ a}

theorem mass_at {u : RV l} (hu : u ∈ mass l a) (i : Fin l) : |u i| ≤ a :=
  (single_le_sum (f:=fun i => |u i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hu

theorem mass_compact (l : ℕ) (a : ℝ) : IsCompact (mass l a) := by
  refine isCompact_Icc.of_isClosed_subset (s:=Set.Icc (fun _ : Fin l => -a) (fun _ => a))
    (isClosed_le (continuous_finset_sum _ (fun j _ => (continuous_apply j).abs)) continuous_const) ?_
  intro u hu
  exact ⟨fun i => (abs_le.mp (mass_at hu i)).1,fun i => (abs_le.mp (mass_at hu i)).2⟩

theorem mass_convex (l : ℕ) (a : ℝ) : Convex ℝ (mass l a) := by
  intro u hu v hv b c hb hc h
  change ∑ i, |(b • u + c • v) i| ≤ a
  calc
    _ ≤ ∑ i, (b * |u i| + c * |v i|) := by
      apply sum_le_sum
      intro i _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simpa only [abs_mul,abs_of_nonneg hb,abs_of_nonneg hc] using abs_add_le (b*u i) (c*v i)
    _ = b * ∑ i, |u i| + c * ∑ i, |v i| := by rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ b * a + c * a := add_le_add (mul_le_mul_of_nonneg_left hu hb) (mul_le_mul_of_nonneg_left hv hc)
    _ = a := by rw [← add_mul,h,one_mul]

end Sampling

end
end LocalXII
