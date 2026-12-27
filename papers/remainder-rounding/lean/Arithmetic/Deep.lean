import Arithmetic.Space
import Arithmetic.Collision

/-! Uniform numerical slack for the finite-grid inverse argument. -/
namespace Arithmetic
open Finset Filter
noncomputable section

structure Deep (m : ℕ) : Prop extends Space m where
  many : m^200 ≤ block m

theorem deep_eventually : ∀ᶠ m : ℕ in atTop, Deep m := by
  filter_upwards [space_eventually,poly_le_block 200] with m h hs
  exact ⟨h,hs⟩

def spread (m : ℕ) : ℝ := Real.exp (-width m/2)
def strideTol (m : ℕ) : ℝ := Real.exp (-3*width m/4)
def steps (n m : ℕ) : ℕ := n / (2 * depth m)

variable {m n d k : ℕ} {a : ℝ}

theorem Deep.pos (h : Deep m) : 0 < depth m :=
  pow_pos (by have := h.ge; omega) _

theorem Deep.fits (h : Deep m) (hd : d ≤ 200) : m^d ≤ block m :=
  (Nat.pow_le_pow_right (by have := h.ge; omega) hd).trans h.many

theorem Deep.size (h : Deep m) : 8*(depth m)^4 ≤ block m := by
  have he := h.room.1
  refine (Nat.mul_le_mul_right _ (show 8 ≤ m by omega)).trans ?_
  rw [depth,show m * (m^40)^4 = m^161 by ring]
  exact h.fits (by decide)

theorem Deep.grid (h : Deep m) (hn : InBlock m n) :
    depth m + depth m*(depth m+1) ≤ n := by
  have hh : depth m ≤ depth m^2 := Nat.le_self_pow (by decide) _
  have hx : depth m^2 ≤ depth m^4 := Nat.pow_le_pow_right h.pos (by decide)
  refine le_trans ?_ (h.size.trans hn.1)
  nlinarith

theorem Deep.sites_le_steps (h : Deep m) (hn : InBlock m n) :
    block m ≤ 4 * depth m * Arithmetic.steps n m := by
  have hd := h.pos
  have hi : depth m ≤ depth m^4 := Nat.le_self_pow (by decide) _
  have hb := h.size.trans hn.1
  have := hn.1
  have ht := Nat.mod_add_div n (2 * depth m)
  have he := Nat.mod_lt n (by omega : 0 < 2 * depth m)
  unfold Arithmetic.steps
  rw [show 4 * depth m = 2 * (2 * depth m) by ring,mul_assoc]
  omega

theorem steps_le (n m : ℕ) : 2 * (depth m * steps n m) ≤ n := by
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem Deep.large (h : Deep m) (hd : d ≤ 200) (ha : width m/8 ≤ a) :
    (m:ℝ)^d < Real.exp a := by
  have he : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := h.ge; omega)
  rw [← Real.log_lt_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  have h1 : (d:ℝ) ≤ 200 := by exact_mod_cast hd
  nlinarith [h.log_one,h.small]

theorem Deep.spread_cost (h : Deep m) : ((depth m:ℝ)+1) * spread m < 1/2 := by
  have hd : (1:ℝ) ≤ depth m := by exact_mod_cast h.pos
  have he : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by have := h.room.1; omega)
  rw [spread,neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  have hw := h.large (d := 41) (by decide) (a := width m/2) (by linarith [width_pos h.ge])
  rw [pow_succ',show (m:ℝ)^40 = depth m by simp [depth]] at hw
  nlinarith

theorem Deep.spread_le (h : Deep m) : spread m ≤ 1/(512*energyBound m) := by
  have he : (64:ℝ) ≤ m := by exact_mod_cast h.room.1
  have hx : (512:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have hw := h.large (d := 34) (by decide) (a := width m/2) (by linarith [width_pos h.ge])
  rw [spread,neg_div,Real.exp_neg,← one_div,energyBound]
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (m:ℝ)^32)).trans
    (by rw [← pow_add]; exact hw.le)

theorem Deep.stride_cost (h : Deep m) : ((depth m:ℝ)+1) * strideTol m ≤ spread m := by
  have hd : (1:ℝ) ≤ depth m := by exact_mod_cast h.pos
  have he : (2:ℝ) ≤ m := by exact_mod_cast h.ge
  rw [strideTol,spread,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  have hw := h.large (d := 41) (by decide) (a := -width m/2 - -3*width m/4) (by linarith [width_pos h.ge])
  rw [pow_succ',show (m:ℝ)^40 = depth m by simp [depth]] at hw
  nlinarith

theorem Deep.stride_energy (h : Deep m) (hn : InBlock m n) (ha : Allowed m a)
    {u : ℕ → ℝ} (he : (∑ i ∈ range n, (u i)^2) ≤ 2 * (energyBound m/(delta m a / 2))) :
    (depth m:ℝ) * (∑ i ∈ range n, u i ^ 2) < steps n m * strideTol m^2 := by
  have hd : (0:ℝ) < depth m := by exact_mod_cast h.pos
  have hm : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by have := h.room.1; omega)
  have he1 : 16 * (depth m:ℝ)^2 * energyBound m < Real.exp (width m/2) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
      (sq_nonneg _)) (by unfold energyBound; positivity : 0 ≤ energyBound m)).trans_lt ?_
    rw [energyBound,depth,Nat.cast_pow,show (m:ℝ) * ((m:ℝ)^40)^2 * (m:ℝ)^32 = (m:ℝ)^113 by ring]
    exact h.large (by decide) (by linarith [width_pos h.ge])
  have he2 : Real.exp (width m/2) ≤ (block m:ℝ) * delta m a * strideTol m^2 := by
    rw [delta_exp,strideTol,sq,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha.1 (scale_pos (show 0 < m by have := h.ge; omega)).le
    unfold width
    linarith
  have hs : (block m:ℝ) ≤ 4 * (depth m:ℝ) * steps n m := by exact_mod_cast h.sites_le_steps hn
  have ht := delta_pos m a
  refine (mul_le_mul_of_nonneg_left he hd.le).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * (depth m:ℝ) * delta m a by positivity)
  calc _
      = 16 * (depth m:ℝ)^2 * energyBound m := by field_simp; ring
    _ < _ := he1
    _ ≤ _ := he2
    _ ≤ 4 * (depth m:ℝ) * steps n m * delta m a * strideTol m^2 := by gcongr
    _ = _ := by ring

end
end Arithmetic
