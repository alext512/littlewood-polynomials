import Arithmetic.SignalLevels
import Arithmetic.ListEstimates

/-! An error bound in (25) independent of the order, request, signal
and real parameter. It also covers the strict factorial test at b+1. -/
namespace Arithmetic.Grid
open Finset Filter
noncomputable section

variable {m n k d D : ℕ} {a η : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}
variable {f : ℕ → ℕ}

def loss (m : ℕ) : ℝ := 600 * cap m / width m + 80 * Real.log m

theorem loss_small (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, loss m ≤ η * width m := by
  filter_upwards [cap_width (by positivity : 0 < 1200 / η),
    log_pow_width 1 (by positivity : 0 < η/160),eventually_ge_atTop 2] with m hc hl hm
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hc
  rw [pow_one] at hl
  have he : 600 * cap m / width m ≤ η/2 * width m := by
    rw [div_le_iff₀ (width_pos hm)]
    linarith
  unfold loss
  linarith

theorem slack_next (hm : Regular m) (hk : k ≤ cap m) (hd : IsPrimePow d) :
    ((mult m k d:ℝ)+1)*Real.log 2 ≤ loss m := by
  have he := mul_le_mul_of_nonneg_left (width_le_scale hm.ge)
    (Nat.cast_nonneg (α := ℝ) (mult m k d))
  have hk' : (k:ℝ) ≤ cap m := by exact_mod_cast hk
  have hh : (mult m k d:ℝ) ≤ 600*cap m/width m := by
    rw [le_div_iff₀ (width_pos hm.ge)]
    linarith [mult_simple hm hk hd,Nat.cast_nonneg (α := ℝ) k]
  refine (mul_le_of_le_one_right (by positivity) (show Real.log 2 ≤ 1 by
    linarith [Real.log_two_lt_d9])).trans ?_
  unfold loss
  linarith [hm.log_one]

theorem next_degree (hm : Regular m) (hk0 : 0 < k) (hk : k ≤ cap m) (hd : IsPrimePow d) :
    score k d - ((mult m k d:ℝ)+1)*Real.log 2 ≤
      ((mult m k d:ℝ)+1)*scale m - Real.log (mult m k d + 1).factorial := by
  have hc : Real.exp (score k d) ≤ cost m (mult m k d+1) :=
    le_of_not_gt fun h => by
      have := mult_lower (strict_degree hm hk0 hk hd) h
      omega
  have ht := Real.log_le_log (Real.exp_pos _) hc
  rw [Real.log_exp,log_cost,Nat.cast_add,Nat.cast_one] at ht
  linarith

theorem next_step (hm : Regular m) {b : ℕ} (hb : b+1 ≤ Arithmetic.depth m) :
    scale m - 80 * Real.log (scale m) ≤
      (((b:ℝ)+1)*scale m - Real.log (b+1).factorial) -
      ((b:ℝ)*scale m - Real.log b.factorial) := by
  have hp := Nat.factorial_pos b
  rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have he := band_log (d := b+1) (m := m) (mem_Icc.mpr ⟨by omega,hb⟩)
  linarith [log_scale_bound (m := m) (by have := hm.room.1; omega)]

theorem charge (hc : Constraints m k a f) (hD : D ≤ Arithmetic.depth m)
    (hd : d ∈ band m) (hp : IsPrimePow d) :
    row (Icc 1 D) d f / d.totient ≤
      score k d + 2 + 384*k / width m := by
  have hw := width_pos hc.deep.ge
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hs : Icc 1 D ⊆ band m := Icc_subset_Icc le_rfl hD
  refine (div_le_div_of_nonneg_right (row_mono _ _ hs) hφ.le).trans ?_
  rw [hc.first_edge hd,hc.first,Nat.cast_succ,ArithmeticFunction.vonMangoldt_apply,if_pos hp,
      score,div_le_iff₀ hφ,add_mul,add_mul,div_mul_cancel₀ _ hφ.ne',div_mul_eq_mul_div]
  have he := (le_div_iff₀ hw).mpr (show row ((band m).erase 1) d f * width m ≤
      384*k*d.totient from by rw [mul_comm]; exact hc.pp_neighbors hd hp)
  linarith [log_base_le_totient hp]

theorem diagonal_charge (hc : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    (f d:ℝ)*(4+Real.log d) ≤ 192*k/width m := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have he := hc.diagonal hd hp
  unfold heft at he
  rw [le_div_iff₀ (width_pos hc.deep.ge)]
  apply le_of_mul_le_mul_right _ hφ
  linarith only [he]

theorem twenty_five (hc : Constraints m k a f) (hD : D ≤ Arithmetic.depth m)
    (hi : Inequality m D a (basePad m k a) f)
    (hd : d ∈ Icc 1 D) (hp : IsPrimePow d) (hu : basePad m k a d < f d) :
    (f d:ℝ)*scale m - Real.log (f d).factorial ≤
      score k d + (1-(a+eps m)/2)*scale m + loss m := by
  have he := hi _ hd hu
  rw [Nat.cast_sub ((Nat.zero_le _).trans_lt hu),Nat.cast_one] at he
  have hl := Real.log_le_log (scale_pos (m := m) (by have := hc.deep.ge; omega)) (scale_le m)
  have hk : (k:ℝ) ≤ cap m := by exact_mod_cast hc.bound
  have hf : 192*k/width m + 384*k/width m ≤ 600*cap m/width m := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (width_pos hc.deep.ge).le
  have hd' : d ∈ band m := (Icc_subset_Icc le_rfl hD) hd
  unfold loss
  linarith only [he,hl,hf,hc.deep.log_one,charge hc hD hd' hp,diagonal_charge hc hd' hp]

theorem uniform_cost (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n k a u B g, Signal m n k a u B g →
      ∀ R : Harmonic.Resolution (ceiling m) n u B g (basePad m k a),
      let f := Harmonic.levels R.G (basePad m k a)
      ∀ d ∈ Icc 1 (ceiling m), basePad m k a d < f d →
        IsPrimePow d ∧
        (f d:ℝ)*scale m - Real.log (f d).factorial ≤
          score k d + (1-(a+eps m)/2)*scale m + η * width m ∧
        score k d - η * width m ≤
          ((mult m k d:ℝ)+1)*scale m - Real.log (mult m k d + 1).factorial ∧
        d ∈ extra m k ∧ f d ≤ mult m k d + 1 := by
  filter_upwards [deep_eventually,eventually_ge_atTop 32768,loss_small hη] with m hm hm' hl
  intro n k a u B g h R f d hd hu
  have hc := constrain hm hm' h R
  have he := hc.surplus ((Icc_subset_Icc le_rfl (ceiling_depth hm')) hd) hu
  have hp := powers_primePow he.1
  refine ⟨hp,(twenty_five hc (ceiling_depth hm') (twenty_one hm hm' h R) hd hp hu).trans
    (by gcongr),?_,he⟩
  refine le_trans ?_ (next_degree hm.toSpace.toRegular h.positive h.bound hp)
  exact sub_le_sub_left ((slack_next hm.toSpace.toRegular h.bound hp).trans hl) _

end
end Arithmetic.Grid
