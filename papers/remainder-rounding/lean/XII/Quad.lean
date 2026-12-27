import Arithmetic.EndpointGrid
import Mathlib.Analysis.Calculus.MeanValue

/-! Local specialization of Paper VI, TopBudget.normFactor_le and ColumnProducts for B §5. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

theorem normFactor_le (k : ℕ) : normFactor k ≤ 2*(k:ℝ)+1 := by
  have hx := normFactor_sq k
  nlinarith [Nat.cast_nonneg (α := ℝ) k]


def bound (D : ℕ) := 2*((D:ℝ)+1)
def slopeBound (D : ℕ) := 2*((D:ℝ)+1)^3
def quadBound (D : ℕ) := 8*((D:ℝ)+1)^4

def factor (i j : ℕ) (x : ℝ) := eval x (L i) * eval x (L j)

variable {D i j b o : ℕ} {x y : ℝ}

theorem factor_continuous (i j : ℕ) : Continuous (factor i j) :=
  (L i).continuous.mul (L j).continuous

theorem norm_le (hi : i ≤ D) : normFactor i ≤ bound D := by
  have he : (i:ℝ) ≤ D := by exact_mod_cast hi
  unfold bound
  linarith [normFactor_le i]

theorem column_sup (hi : i ≤ D) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (L i)| ≤ bound D := (L_bound _ hx).trans (norm_le hi)

theorem column_lip (hi : i ≤ D) :
    Lip (fun x => eval x (L i)) (slopeBound D) := by
  intro x hx y hy
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => ((L i).hasDerivAt z).differentiableAt) ?_ (convex_Icc 0 1) hy hx
  intro z hz
  rw [Polynomial.deriv,Real.norm_eq_abs]
  refine (L_derivative_bound i hz).trans ?_
  have he : (i:ℝ) ≤ D := by exact_mod_cast hi
  calc _
      ≤ bound D * (((D:ℝ)+1)*(D+1)) := by
        have := normFactor_pos i
        have := norm_le hi
        gcongr <;> linarith
    _ = _ := by unfold bound slopeBound; ring

theorem factor_sup (hi : i ≤ D) (hj : j ≤ D) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |factor i j x| ≤ quadBound D := by
  rw [factor,abs_mul]
  have hb : 0 ≤ bound D := by unfold bound; positivity
  refine (mul_le_mul (column_sup hi hx) (column_sup hj hx) (abs_nonneg _) hb).trans ?_
  unfold bound quadBound
  have he := pow_le_pow_right₀ (show (1:ℝ) ≤ D+1 by simp) (show 2 ≤ 4 by decide)
  linarith [sq_nonneg ((D:ℝ)+1)]

theorem factor_lip (hi : i ≤ D) (hj : j ≤ D) : Lip (factor i j) (quadBound D) := by
  intro x hx y hy
  have he : factor i j x - factor i j y =
      (eval x (L i)-eval y (L i))*eval x (L j) +
      (eval x (L j)-eval y (L j))*eval y (L i) := by unfold factor; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hs : 0 ≤ slopeBound D := by unfold slopeBound; positivity
  refine (add_le_add (mul_le_mul (column_lip hi x hx y hy) (column_sup hj hx) (abs_nonneg _)
      (by positivity)) (mul_le_mul (column_lip hj x hx y hy) (column_sup hi hy) (abs_nonneg _)
      (by positivity))).trans_eq ?_
  unfold quadBound slopeBound bound
  ring

theorem diagonal_grid (hi : i ≤ D) (hj : j ≤ D) (hb : 0 < b) (ho : o ≤ 1) :
    |(∑ k ∈ range b, factor i j (point b (k+o))) / b - (if i = j then 1 else 0)| ≤
      quadBound D / b := by
  rw [← orthonormal]
  exact riemann (factor_continuous _ _) (factor_lip hi hj) (by unfold quadBound; positivity) hb ho

end
end XII.Frame
