import Arithmetic.Weights

/-! Absorb the factorial and the diagonal loss for coarse estimates.
Keep the unabsorbed inequality for the final multiplicity comparison. -/
namespace Arithmetic
open Finset
noncomputable section

def band (m : ℕ) := Icc 1 (depth m)
def rowCap (m : ℕ) := 10000 * Real.log m ^ 2

variable {m d D : ℕ} {f p : ℕ → ℕ} {s : Finset ℕ} {L : ℝ}

theorem band_log (hd : d ∈ band m) : Real.log d ≤ 40 * Real.log m := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  have he := Real.log_le_log (by positivity : 0 < (d:ℝ)) (by exact_mod_cast hu : (d:ℝ) ≤ depth m)
  rwa [depth,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he

theorem Regular.row_small (hm : Regular m) : 1000000 * rowCap m ≤ width m := by
  unfold rowCap
  linarith [hm.log (d := 2) (by decide)]

theorem Regular.row_square (hm : Regular m) : 100 * rowCap m ^ 2 ≤ width m := by
  unfold rowCap
  linarith [hm.log (d := 4) (by decide)]

theorem Regular.row_log (hm : Regular m) : 40 * Real.log m ≤ rowCap m := by
  unfold rowCap
  nlinarith [hm.log_one]

theorem Regular.edges (hm : Regular m) (hd : d ∈ band m) (hs : s ⊆ band m) :
    ∑ e ∈ s, edge d e ≤ rowCap m := by
  have hd0 := (mem_Icc.mp hd).1
  have hD : (1:ℝ) ≤ depth m :=
    by exact_mod_cast hd0.trans (mem_Icc.mp hd).2
  have ht := Real.log_le_log (by positivity : 0 < (depth m:ℝ)+1)
    (show (depth m:ℝ)+1 ≤ 2*depth m by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at ht
  simp only [edge,sum_add_distrib]
  refine (add_le_add (down_sum hd0 _) (up_sum hd0 hs)).trans ?_
  rw [depth,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at ht ⊢
  unfold rowCap
  nlinarith [hm.log_one,band_log hd,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left ht
    (Real.log_natCast_nonneg m)]

theorem row_upper (hm : Regular m) (hd : d ∈ band m) (hs : s ⊆ band m) (hL : 0 ≤ L)
    (h : ∀ i ∈ s, heft f i ≤ L) : row s d f ≤ rowCap m * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm.edges hd hs) hL)
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (edge_nonneg _ _)

theorem row_mono (d : ℕ) (f : ℕ → ℕ) {t : Finset ℕ} (h : s ⊆ t) :
    row s d f ≤ row t d f := sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
      mul_nonneg (edge_nonneg _ _) (heft_nonneg _ _)

theorem log_side_row (hd : d ∈ band m) (f : ℕ → ℕ) :
    Real.log (sideNorm (depth m) d f) ≤ heft f d * Real.log d + row (band m) d f := by
  refine (log_side hd f).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [heft,mul_assoc]
  · refine le_trans ?_ (row_mono _ _ (erase_subset d (band m)))
    exact le_of_eq (sum_congr rfl fun e he =>
      (edge_mul (mem_Icc.mp (mem_of_mem_erase he)).1 d f).symm)

theorem PriceBound.raw (h : PriceBound m p f) (hd : d ∈ band m) (hu : p d < f d) :
    (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * scale m + width m/2 - Real.log (f d).factorial) ≤
      heft f d * (4+Real.log d) + row (band m) d f := by
  have he := log_side_row hd f
  unfold heft at *
  linarith [h d hd hu]

theorem absorb_diag (hm : Regular m) (hd : d ∈ band m) {r : ℕ}
    (hr : 0 < r) (hrD : r ≤ depth m) :
    width m * (r:ℝ) / 4 + r * (4+Real.log d) ≤
    ((r-1:ℕ):ℝ) * scale m + width m/2 - Real.log r.factorial := by
  have hs : (r:ℝ) * (4+Real.log d + Real.log r) ≤ (r:ℝ) * (width m/4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [band_log hd,band_log (show r ∈ band m from mem_Icc.mpr ⟨hr,hrD⟩),hm.small,hm.log_one]
  rw [Nat.cast_sub hr,Nat.cast_one]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [factorial_log (le_refl r),width_le_scale hm.ge,width_pos hm.ge]

theorem PriceBound.absorb (h : PriceBound m p f) (hm : Regular m)
    (hd : d ∈ band m) (hu : p d < f d) (hf : f d ≤ depth m) :
    width m * heft f d / 4 ≤ row (band m) d f := by
  have he := mul_le_mul_of_nonneg_left (absorb_diag hm hd ((Nat.zero_le _).trans_lt hu) hf)
    (Nat.cast_nonneg (α := ℝ) d.totient)
  have hw := h.raw hd hu
  unfold heft at *
  linarith

end
end Arithmetic
