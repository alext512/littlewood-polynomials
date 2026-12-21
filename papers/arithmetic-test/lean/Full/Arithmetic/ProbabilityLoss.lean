import Arithmetic.GridCount
import Arithmetic.ResolutionClose
import Arithmetic.MarginTransfer

/-! Probability estimates in §14 from the stronger amplitude bound
actually attained by the corrected means. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial Fourier Biased
noncomputable section

variable {m b k : ℕ} {a : ℝ} {w : ℕ → ℝ} {G H : ℤ[X]} {r : Bool}

theorem tilt_budget (hm : Regular m) (ha : Allowed m a) :
    Real.exp (-(delta m a / 2) / 2) ≤ 1 - 2 * (delta m a / 16) := by
  let d := delta m a
  have hd : 0 < d := delta_pos _ _
  have hx : d ≤ 1 := (delta_le_margin _ _).trans (margin_le_one hm.ge ha)
  have he : 1 + d/4 ≤ Real.exp (d/4) := by linarith [Real.add_one_le_exp (d/4)]
  rw [show -(delta m a / 2) / 2 = -(d/4) by unfold d; ring,Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [mul_comm _ (Real.exp _)]
  change 1 ≤ _ * (1 - 2*(d/16))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by linarith))
  nlinarith

theorem assignment_le (hm : Regular m) (ha : Allowed m a)
    (h : Ready m (b+b) k r a G H w) (t : ℕ) (hl : b ≤ t) (hu : t ≤ b+b)
    (f : Sample t) :
    weight (restrictTo t w) f ≤ (1 - delta m a / 16)^b := by
  have hd := delta_pos m a
  refine (single_le (by positivity : 0 ≤ delta m a / 2)
    (fun i => h.small i (i.isLt.trans_le hu)) f).trans ?_
  have he : -(delta m a / 2) / 2 * (t:ℝ) ≤ b * (-(delta m a / 2) / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast hl) (by linarith)
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [tilt_budget hm ha]) _

theorem reflection_le (hm : Regular m) (ha : Allowed m a)
    (h : Ready m (b+b) k false a G H w)
    (S : Finset (Sample (b+b))) (hs : ∀ f ∈ S, Mirror (b+b) k (signs f)) :
    ∑ f ∈ S, weight (restrictTo (b+b) w) f ≤
      (1-2*(delta m a / 16)*(1-delta m a / 16))^b := by
  have hd := delta_pos m a
  refine (mirror_mass (by positivity : 0 ≤ delta m a / 2)
    (fun i => h.small i i.isLt) S hs).trans ?_
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by nlinarith [tilt_budget hm ha]) _

theorem strong_cost (hm : Regular m) (he : energyBound m ≤ Real.exp (width m))
    (hs : Roster m k (retained m k a)) (hn : InBlock m (b+b)) (ha : Allowed m a) :
    Real.log 4 + rowCount m k (retained m k a) * Real.log (LocalFourier.modulus m k:ℝ) +
      ((block m:ℝ)^eps m + 1) ≤ delta m a / 2 * b / 2 := by
  have hh : 1 + (rowCount m k (retained m k a):ℝ) * Real.log (LocalFourier.modulus m k:ℝ) ≤
      modeCost m k (retained m k a) :=
    LocalFourier.size_ge _ (LocalFourier.modulus_pos _ _)
  linarith only [hh,modeCost_bound hm hs,modeCost_pos m k (retained m k a),
    realize_cost hm.room hn ha he]

theorem mass_left (hm : Regular m) (he : energyBound m ≤ Real.exp (width m))
    (hs : Roster m k (retained m k a)) (hn : InBlock m (b+b)) (ha : Allowed m a)
    (hc : CloseGrid m (b+b) k a) (h : Ready m (b+b) k false a G H w) :
    (2:ℝ)^(-modeCost m k (retained m k a)-1) <
      ∑ f ∈ asymmetric b k (hits (table hs (b+b)) (restrictTo (b+b) H.coeff)),
        weight (restrictTo (b+b) w) f := by
  classical
  let S := hits (table hs (b+b)) (restrictTo (b+b) H.coeff)
  let T := asymmetric b k S
  let W := weight (restrictTo (b+b) w)
  have ht : T ⊆ S := filter_subset _ _
  have hp := full_probability hs hn hc h
  have hd := delta_pos m a
  have hv : ∑ f ∈ S \ T, W f ≤ Real.exp (-(delta m a / 2)/2*b) := by
    refine mirror_mass (k := k) (w := restrictTo (b+b) w)
      (by positivity : 0 ≤ delta m a / 2) (fun i => h.small i i.isLt) _ ?_
    intro f hf
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hf
    exact of_not_not fun h' => hu (mem_asymmetric.mpr ⟨hl,h'⟩)
  have hu : ∑ f ∈ S \ T, W f ≤ (2:ℝ)^(-modeCost m k (retained m k a))/2 := by
    rw [reciprocal_cost,quarter (LocalFourier.modulus_pos _ _)]
    refine hv.trans (Real.exp_le_exp.mpr ?_)
    linarith only [strong_cost hm he hs hn ha,Real.rpow_nonneg
      (Nat.cast_nonneg (α := ℝ) (block m)) (eps m)]
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  change _ < ∑ f ∈ T, W f
  change _ < ∑ f ∈ S, W f at hp
  linarith only [hp,hu,sum_sdiff ht (f := W)]

end
end Arithmetic.Grid
