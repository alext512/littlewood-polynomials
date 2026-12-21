import Arithmetic.MeanPolynomial
import Arithmetic.MomentKernel

/-! Exact lengths of residue progressions and the equal subintervals
on each progression in §20. In particular no final row is discarded. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre
noncomputable section

def count (n J r : ℕ) := n / J + if r < n % J then 1 else 0
def site (J r i : ℕ) := J*i+r

variable {n J i j r : ℕ}

theorem count_pos (hJ : 0 < J) (hn : J ≤ n) (r : ℕ) : 0 < count n J r :=
  (Nat.div_pos hn hJ).trans_le (Nat.le_add_right _ _)

theorem site_lt (hJ : 0 < J) (hr : r < J) : site J r i < n ↔ i < count n J r := by
  have he := Nat.div_add_mod n J
  have hu := Nat.mod_lt n hJ
  unfold site count
  rcases lt_trichotomy i (n/J) with h|h|h
  · have hh := Nat.mul_le_mul_left J h
    rw [Nat.mul_succ] at hh
    omega
  · rw [h]
    split_ifs <;> omega
  · have hh := Nat.mul_le_mul_left J h
    rw [Nat.mul_succ] at hh
    split_ifs <;> omega

theorem site_mod (hr : r < J) (i : ℕ) : site J r i % J = r := by
  rw [site,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem site_div (hr : r < J) (i : ℕ) : site J r i / J = i := by
  rw [site,Nat.mul_add_div (by omega : 0 < J),Nat.div_eq_of_lt hr,add_zero]

theorem row_col (j J : ℕ) : site J (j%J) (j/J) = j := Nat.div_add_mod j J

theorem count_at (hJ : 0 < J) (hj : j < n) : j/J < count n J (j%J) :=
  (site_lt hJ (Nat.mod_lt j hJ)).mp (by rwa [row_col])

theorem by_residue {A : Type*} [AddCommMonoid A] (hJ : 0 < J) (n : ℕ) (g : ℕ → A) :
    ∑ j ∈ range n, g j = ∑ r ∈ range J, ∑ i ∈ range (count n J r), g (site J r i) := by
  rw [sum_sigma']
  refine sum_bij' (fun j _ => ⟨j%J,j/J⟩) (fun u _ => site J u.1 u.2) ?_ ?_ ?_ ?_ ?_
  · exact fun j hj => mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt _ hJ),
      mem_range.mpr (count_at hJ (mem_range.mp hj))⟩
  · intro u hu
    obtain ⟨hr,hi⟩ := mem_sigma.mp hu
    exact mem_range.mpr ((site_lt hJ (mem_range.mp hr)).mpr (mem_range.mp hi))
  · exact fun j _ => row_col j J
  · rintro ⟨r,i⟩ hi
    have hr : r < J := mem_range.mp (mem_sigma.mp hi).1
    simp only [site_mod hr,site_div hr]
  · exact fun j _ => congrArg g (row_col j J).symm

theorem count_error (hJ : 0 < J) (n r : ℕ) :
    |(J:ℝ) * count n J r - n| ≤ J := by
  have he := Nat.div_add_mod n J
  have hu := Nat.mod_lt n hJ
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    norm_cast
    unfold count
    rw [Nat.mul_add]
    split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  · rw [sub_le_iff_le_add]
    norm_cast
    unfold count
    rw [Nat.mul_add]
    omega

def cell (q i : ℕ) := Set.Icc (point q i) (point q (i+1))

theorem cell_mem {x : ℝ} (hi : i < n) (hx : x ∈ cell n i) :
    x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(point_mem (by omega : 0 < n) (by omega : i ≤ n)).1.trans hx.1,
    hx.2.trans (point_mem (by omega : 0 < n) hi).2⟩

theorem cell_error_site (hJ : 0 < J) (hn : J ≤ n) (hr : r < J)
    (hi : i < count n J r) {x : ℝ} (hx : x ∈ cell (count n J r) i) :
    |point n (site J r i + 1)-x| ≤ 2*J/n := by
  let q := count n J r
  have hq : (0:ℝ) < q := by exact_mod_cast count_pos hJ hn r
  have hn' : (0:ℝ) < n := by exact_mod_cast hJ.trans_le hn
  obtain ⟨hx0,hx1⟩ := cell_mem hi hx
  obtain ⟨hl,hu⟩ := hx
  rw [point,div_le_iff₀ hq] at hl
  rw [point,le_div_iff₀ hq,Nat.cast_succ] at hu
  have h₀ : (r:ℝ)+1 ≤ J := by exact_mod_cast hr
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) J)
  have h₂ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) J)
  have h₃ : |((J:ℝ)*q-n)*x| ≤ J := by
    rw [abs_mul,abs_of_nonneg hx0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans (count_error hJ n r)
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
  rw [point,div_sub' hn'.ne',abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn',site]
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂,h₄,h₅,Nat.cast_nonneg (α := ℝ) r],
    by linarith only [h₁,h₀,h₄,h₅]⟩

end
end Arithmetic.ContinuousTime
