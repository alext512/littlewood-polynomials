import Arithmetic.UnevenGrid

/-! Reading bounded measurable functions on the product space
using the exact interval on each progression. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset Legendre
noncomputable section

abbrev Profile := ℕ → ℝ → ℝ

def avg (q i : ℕ) (f : ℝ → ℝ) :=
  q * ∫ t in point q i..point q (i+1), f t

def read (n J : ℕ) (f : Profile) (j : ℕ) := avg (count n J (j%J)) (j/J) (f (j%J))
def spare (f : Profile) : Profile := fun r t => 1-|f r t|

variable {f g : ℝ → ℝ} {a b C : ℝ} {q i j n J r : ℕ}

theorem cell_int (hf : IntervalIntegrable f volume 0 1) (hi : i < q) :
    IntervalIntegrable f volume (point q i) (point q (i+1)) := by
  apply hf.mono_set
  rw [Set.uIcc_of_le zero_le_one]
  exact Set.uIcc_subset_Icc (point_mem (by omega) hi.le) (point_mem (by omega) hi)

theorem avg_const (hq : 0 < q) (i : ℕ) (x : ℝ) : avg q i (fun _ => x) = x := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul,point_step]
  field_simp

theorem avg_bound (hi : i < q) (h : ∀ t ∈ cell q i, |f t| ≤ C) :
    |avg q i f| ≤ C := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh := point_mono q (Nat.le_succ i)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (C := C) (a := point q i) (b := point q (i+1)) (fun t ht => by
      rw [Set.uIoc_of_le hh] at ht
      rw [Real.norm_eq_abs]
      exact h t ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh),point_step] at he
  rw [avg,abs_mul,abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_left he hq.le).trans_eq (by field_simp)

theorem avg_mono (hi : i < q) (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ t ∈ cell q i, f t ≤ g t) :
    avg q i f ≤ avg q i g := by
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
    (point_mono _ (Nat.le_succ i)) (cell_int hf hi) (cell_int hg hi) h) (by positivity)

theorem avg_abs_le (q i : ℕ) (f : ℝ → ℝ) : |avg q i f| ≤ avg q i (fun t => |f t|) := by
  rw [avg,avg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ))]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs
    (point_mono _ (Nat.le_succ i))) (by positivity)

theorem sum_avg (hq : 0 < q) (hf : IntervalIntegrable f volume 0 1) :
    ∑ i ∈ range q, avg q i f = q * timeMean f := by
  unfold avg
  rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a := point q) (n := q) (fun _ hi => cell_int hf hi),point_zero,point_one hq]
  rfl

theorem read_site (n : ℕ) (hr : r < J) (i : ℕ) (f : Profile) :
    read n J f (site J r i) = avg (count n J r) i (f r) := by
  rw [read,site_mod hr,site_div hr]

def Bounded (J : ℕ) (f : Profile) (C : ℝ) : Prop :=
  ∀ r < J, OnUnit (f r) C

theorem OnUnit.weaken (hf : OnUnit f a) (h : a ≤ b) : OnUnit f b :=
  ⟨hf.meas,fun t ht => (hf.bound t ht).trans h⟩

theorem Bounded.weaken {F : Profile} (hf : Bounded J F a) (h : a ≤ b) : Bounded J F b :=
  fun i hi => (hf i hi).weaken h

theorem Bounded.spare_bound {F : Profile} (hf : Bounded J F 1) : Bounded J (spare F) 1 := by
  intro i hi
  refine ⟨measurable_const.sub (continuous_abs.measurable.comp (hf _ hi).meas),?_⟩
  intro t ht
  rw [spare,abs_of_nonneg (sub_nonneg.mpr ((hf _ hi).bound t ht))]
  exact sub_le_self _ (abs_nonneg _)

theorem Bounded.read_bound {F : Profile} (hf : Bounded J F C) (hJ : 0 < J) (hj : j < n) :
    |read n J F j| ≤ C := by
  have hi := count_at hJ hj
  exact avg_bound hi fun _ ht => (hf _ (Nat.mod_lt j hJ)).bound _ (cell_mem hi ht)

theorem Bounded.read_both {F : Profile} {ρ : ℝ} (hf : Bounded J F (1-ρ))
    (hJ : 0 < J) (hj : j < n) :
    ρ ≤ read n J (spare F) j ∧ |read n J F j| + read n J (spare F) j ≤ 1 := by
  let r := j%J
  let i := j/J
  let q := count n J r
  have hi : i < q := count_at hJ hj
  have hq : 0 < q := (Nat.zero_le _).trans_lt hi
  have he := hf _ (Nat.mod_lt j hJ)
  have hc : avg q i (spare F r) = 1 - avg q i (fun t => |F r t|) := by
    have hh := avg_const hq i 1
    rw [avg] at hh
    unfold spare
    rw [avg,intervalIntegral.integral_sub (_root_.intervalIntegrable_const)
      (cell_int he.integrable.abs hi),mul_sub,hh,avg]
  change ρ ≤ avg q i (spare F r) ∧ |avg q i (F r)| + avg q i (spare F r) ≤ 1
  rw [hc]
  have hb : |avg q i (fun t => |F r t|)| ≤ 1-ρ := by
    apply avg_bound hi
    intro t ht
    rw [abs_abs]
    exact he.bound _ (cell_mem hi ht)
  exact ⟨by linarith [(abs_le.mp hb).2],by linarith [avg_abs_le q i (F r)]⟩

end
end Arithmetic.ContinuousTime
