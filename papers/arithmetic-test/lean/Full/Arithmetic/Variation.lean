import Arithmetic.PairSlack

/-! A finite criterion for forced variation. The two projections drop
a whole tail of primes, with or without the distinguished prime. There
is no requirement that the product of all omitted primes fit the grid. -/
namespace Arithmetic
open Finset
noncomputable section

variable {J L M T B d : ℕ} {u v : ℕ → ℝ} {f : Table} {U V F : ℝ}

theorem truncated_lower (h : ∀ i, Function.Periodic (f i) J) (hf : TableBound T J f 1)
    (hu : Function.Periodic u L) (hl : L ∣ J) (hj : 0 < J) (hb : 8 ≤ B)
    (hbig : (J:ℝ)*B ≤ motion J d u)
    (hsmall : (L:ℝ)*motion J d u ≤ J*(T:ℝ))
    (hnear : 4*distance J (column T f) u ≤ motion J d u) :
    (J:ℝ)*B ≤ 128*L*∑ j ∈ range J, deficit T B f j := by
  let D := motion J d u
  let C := (L:ℝ)*D/((J:ℝ)*B)*32
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  have hp' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hD : 0 < D := (mul_pos hp hp').trans_le hbig
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hl hj
  have hC : 1 ≤ C := by
    have hh := (one_le_div (mul_pos hp hp')).mpr (hbig.trans (le_mul_of_one_le_left hD.le hL))
    unfold C
    change 1 ≤ ↑L * D / (↑J * ↑B) at hh
    linarith
  have h1 (j : ℕ) : |u j-u (j+d)| ≤ (T:ℝ) :=
    le_of_mul_le_mul_left ((motion_cap hu hl hj d j).trans hsmall) hp
  have h2 (j : ℕ) : |u j-u (j+d)| ≤ C * ((B:ℝ)/32) := by
    rw [show C * ((B:ℝ)/32) = (L:ℝ)*D/J by unfold C; field_simp; ring]
    rw [le_div_iff₀ hp,mul_comm]
    exact motion_cap hu hl hj d j
  have hh := total_truncated h hf (repeats hu hl) hj d B hC h1 h2
  have he : D ≤ 4*C*∑ j ∈ range J, deficit T B f j := by
    change D ≤ _ at hh
    change _ ≤ D at hnear
    linarith only [hh,hnear]
  have hv := mul_le_mul_of_nonneg_right he (mul_pos hp hp').le
  apply le_of_mul_le_mul_left _ hD
  refine hv.trans_eq ?_
  unfold C
  field_simp
  ring

theorem variation (h : ∀ i, Function.Periodic (f i) J) (hf : TableBound T J f 1)
    (hj : 0 < J) (hl : L ∣ J) (hm : M ∣ J) (hb : 8 ≤ B) (ht : B ≤ T)
    (hd : M ∣ d) (he : F ≤ motion J d (column T f) + J)
    (hu : slack T J (projectTable J L f) ≤ U)
    (hv : slack T J (projectTable J M f) ≤ V)
    (hbig : (J:ℝ)*B + J + 12*U ≤ F)
    (hsmall : (L:ℝ)*(4*U+4*V) ≤ J*(T:ℝ)) :
    (J:ℝ)*B ≤ 128*L*slack T J (smooth T B f) := by
  let u := column T (projectTable J L f)
  let v := column T (projectTable J M f)
  have hu' : Function.Periodic u L := projected_periodic h L T
  have hv' : Function.Periodic v M := projected_periodic h M T
  have h1 : distance J (column T f) u ≤ 2*U :=
    (projection_error h hf hj hl).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have h2 : distance J (column T f) v ≤ 2*V :=
    (projection_error h hf hj hm).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have h3 := motion_compare (column_periodic h T) (repeats hu' hl) d
  have h4 := motion_compare (repeats hu' hl) (repeats hv' hm) d
  rw [motion_zero hv' hd] at h4
  have hh := distance_triangle J u (column T f) v
  rw [distance_symm J u (column T f)] at hh
  have hU : 0 ≤ U := by linarith only [h1,distance_nonneg J (column T f) u]
  have hpos : 0 ≤ (J:ℝ)*B := by positivity
  have h5 : motion J d u ≤ 4*U+4*V := by linarith only [h1,h2,h4,hh]
  have h6 : (J:ℝ)*B ≤ motion J d u := by linarith only [h1,h3,hbig,he,hU]
  have h7 : 4*distance J (column T f) u ≤ motion J d u := by linarith only [h1,h3,hbig,he,hpos]
  refine (truncated_lower h hf hu' hl hj hb h6
    ((mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans hsmall) h7).trans ?_
  exact mul_le_mul_of_nonneg_left (smooth_slack hf hb ht) (by positivity)

end
end Arithmetic
