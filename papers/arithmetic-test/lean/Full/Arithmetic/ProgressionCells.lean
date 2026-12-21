import Arithmetic.CellMeans

/-! Mapping the finite grid to the product with time. Each step
function reads back to its original sites, including the final one. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset Legendre
noncomputable section

def cellNumber (q : ℕ) (x : ℝ) := ⌈x*q⌉₊ - 1

def toProduct (n J : ℕ) (u : ℕ → ℝ) : Profile :=
  fun r x => u (site J (r%J) (cellNumber (count n J (r%J)) x))

variable {q n J i r j : ℕ} {x C : ℝ} {u : ℕ → ℝ}

theorem cellNumber_mono (q : ℕ) : Monotone (cellNumber q) :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg _))) _

theorem cellNumber_lt (hq : 0 < q) (hx : x ∈ Set.Icc (0:ℝ) 1) : cellNumber q x < q := by
  have he : ⌈x*q⌉₊ ≤ q := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2)
  unfold cellNumber
  omega

theorem cellNumber_eq (hi : i < q)
    (hx : x ∈ Set.Ioc (point q i) (point q (i+1))) : cellNumber q x = i := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨hl,hu⟩ := hx
  rw [point,div_lt_iff₀ hq,← Nat.lt_ceil] at hl
  rw [point,le_div_iff₀ hq,← Nat.ceil_le] at hu
  unfold cellNumber
  omega

theorem toProduct_bounded (hJ : 0 < J) (hn : J ≤ n) (hu : ∀ j < n, |u j| ≤ C) :
    Bounded J (toProduct n J u) C := by
  intro r hr
  refine ⟨(measurable_of_countable (fun i => u (site J (r%J) i))).comp
    (cellNumber_mono _).measurable,?_⟩
  intro x hx
  have hl := Nat.mod_lt r hJ
  exact hu _ ((site_lt hJ hl).mpr (cellNumber_lt (count_pos hJ hn _) hx))

theorem toProduct_periodic (n J : ℕ) (u : ℕ → ℝ) : Function.Periodic (toProduct n J u) J := by
  intro r
  funext t
  simp [toProduct]

theorem read_toProduct (hJ : 0 < J) (hj : j < n) (u : ℕ → ℝ) :
    read n J (toProduct n J u) j = u j := by
  let q := count n J (j%J)
  let i := j/J
  have hi : i < q := count_at hJ hj
  change avg q i (toProduct n J u (j%J)) = _
  apply Eq.trans _ (avg_const ((Nat.zero_le _).trans_lt hi) i (u j))
  rw [avg,avg]
  apply congrArg ((q:ℝ)*·)
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le (point_mono _ (Nat.le_succ i))] at hx
  unfold toProduct
  rw [Nat.mod_mod,cellNumber_eq hi hx]
  exact congrArg u (row_col j J)

end
end Arithmetic.ContinuousTime
