import Arithmetic.LayerSum
import Arithmetic.BoundSeventeen

/-! A row satisfying (15) in the original basis. The shift correction
is integer-valued only on the grid initially. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial
open scoped Classical
noncomputable section

structure Signal (m n k : ℕ) (a : ℝ) (u B : ℕ → ℝ) (g : ℕ → ℤ) : Prop where
  grid : InBlock m n
  positive : 0 < k
  bound : k ≤ cap m
  level : Allowed m a
  span : BaseSpan m n k (retained m k a) B
  off : ∀ i < n, u i = B i + (g i:ℝ)
  near : ∀ i < n, |u i| ≤ 1/2
  energy : ∑ i ∈ range n, (u i)^2 ≤ 4 * modeCost m k (retained m k a) / (delta m a / 16)

variable {m n k : ℕ} {a : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}

theorem Signal.list (h : Signal m n k a u B g) (hm : Room m) :
    Roster m k (retained m k a) :=
  ordinary_roster hm h.positive h.bound h.level.1 (h.level.2.trans (by norm_num))

theorem Signal.row (h : Signal m n k a u B g) (hm : Regular m) :
    CloseRow m n k a u g := by
  have hs := h.list hm.room
  refine ⟨h.grid,h.positive,h.bound,h.level,?_,h.near,h.energy.trans ?_⟩
  · refine ((base_span_iff hs B).mp h.span).congr ?_
    intro i hi
    change B i = u i - (g i:ℝ)
    rw [h.off i hi,add_sub_cancel_right]
  · have hd := delta_pos m a
    have hh := modeCost_bound hm hs
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh hd.le]

theorem ceiling_depth (hm' : 32768 ≤ m) : ceiling m ≤ Arithmetic.depth m :=
  (ceiling_bounds hm').2.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem ceiling_five (hm' : 32768 ≤ m) : m^5 ≤ ceiling m :=
  (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 13)).trans (ceiling_bounds hm').1.le

theorem Signal.layers (h : Signal m n k a u B g) (hm : Deep m) (hm' : 32768 ≤ m) :
    Arithmetic.layers (ceiling m) (basePad m k a) = basePoly m k a :=
  layers_base hm.room h.bound h.level (ceiling_five hm')

theorem Signal.allowance (h : Signal m n k a u B g) (hm : Deep m) (hm' : 32768 ≤ m)
    (i : ℕ) : basePad m k a i ≤ ceiling m :=
  (padding_le _ _ _ _).trans ((Nat.succ_le_of_lt
    ((h.bound.trans (cap_size hm.ge)).trans_lt (Nat.pow_lt_pow_right (by omega) (by decide : 3 < 5)))).trans (ceiling_five hm'))

theorem Signal.extend (h : Signal m n k a u B g) (hm : Deep m) (hm' : 32768 ≤ m) :
    ∃ (A : ℤ[X]) (G : ℕ → ℤ), Tiny (basePoly m k a) A (ceiling m) ∧
      (∀ i, |A.coeff i| ≤ 1) ∧ (∀ i < n, G i = g i) ∧ Symmetry.act A G = 0 ∧
      ∀ b ≤ ceiling m+1, Symmetry.act (expand ℤ b A) G = 0 := by
  obtain ⟨A,hA,hc⟩ := find_short hm.toSpace.toRegular hm' (h.list hm.room) h.level
  have hr := h.row hm.toSpace.toRegular
  have hd := ceiling_depth hm'
  have he : ((ceiling m:ℝ)+1) * spread m < 1 := by
    refine lt_of_le_of_lt ?_ (hm.spread_cost.trans (by norm_num))
    have hh : (ceiling m:ℝ) ≤ Arithmetic.depth m := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hn : ceiling m + ceiling m * (ceiling m + 1) ≤ n := by
    apply le_trans _ (hm.grid h.grid)
    gcongr
  obtain ⟨G,hG,hg,hb⟩ := hA.prolong hr.recur (hr.small hm) (Real.exp_pos _).le he hn
  exact ⟨A,G,hA,hc,hG,hg,hb⟩

end
end Arithmetic.Grid
