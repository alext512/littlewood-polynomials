import Arithmetic.SignalLeading
import Arithmetic.MangoldtRows
import Arithmetic.Rows

/-! The logarithmic estimate (21), retaining the actual a and the
factorial. All losses are explicit. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {m n k b D d : ℕ} {a E : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}
variable {p f : ℕ → ℕ}

def envelope (m : ℕ) (a : ℝ) :=
  Real.exp (75 * Real.log (scale m) - (a+eps m)/2 * scale m)

theorem Signal.allowance_bound (h : Signal m n k a u B g)
    (hm : Regular m) (hm' : 32768 ≤ m) (i : ℕ) (hi : i < n) :
    |u i| ≤ envelope m a := by
  obtain ⟨A,hA,hc⟩ := find_short hm hm' (h.list hm.room) h.level
  have he := square_estimate hA hc (h.row hm).recur (base_monic hm.room h.bound h.level)
    (base_reverse hm.room h.bound a) h.near ((Nat.zero_le _).trans_lt (ceiling_bounds hm').1) hi
  have hg := he.trans (square_budget hm hm' (h.list hm.room) h.grid h.energy)
  apply le_of_sq_le_sq _ (show 0 ≤ envelope m a from (Real.exp_pos _).le)
  rw [sq_abs]
  refine hg.trans_eq ?_
  have hs : 0 < scale m := by linarith [hm.scale_large]
  rw [Real.rpow_def_of_pos (by exact_mod_cast block_pos m : (0:ℝ) < block m),
    ← Real.exp_log (pow_pos hs 150),Real.log_pow,← Real.exp_add,envelope,sq,← Real.exp_add]
  push_cast
  unfold scale
  congr 1
  ring

theorem weighted_log (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hb : D^4+(f d-1)*b < n) (hb0 : 0 < b)
    (hr : Recurs n ((Arithmetic.layers D p).map toC) ((fun i => (u i:ℂ))-intSeq g))
    (hs : ∀ i < n, |u i| ≤ envelope m a) :
    (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * Real.log b +
      (a+eps m)/2 * scale m - 75 * Real.log (scale m)) ≤
      Real.log (sideNorm D d f) + (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * Real.log 2) := by
  have h0 := (mem_Icc.mp hd).1
  have ht : ((b:ℝ)^(f d-1))^d.totient ≤
      sideNorm D d f * (2^(f d-1) * envelope m a)^d.totient := by
    refine (le_mul_of_one_le_right (by positivity) (h.lower hd hu)).trans ?_
    rw [← Complex.card_primitiveRoots,sideNorm,← prod_const,← prod_const,← prod_mul_distrib,
      ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro z hz
    exact h.diff_bound hd hu ((mem_primitiveRoots h0).mp hz) hb hr fun i hi => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hs i hi
  have he := Real.log_le_log (by positivity) ht
  rw [envelope,Real.log_pow,Real.log_pow,Real.log_mul (h.side_pos hd).ne' (by positivity),
    Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at he
  linarith

theorem side_cost (hd : d ∈ Icc 1 D) (f : ℕ → ℕ) :
    Real.log (sideNorm D d f) ≤ heft f d * Real.log d + row (Icc 1 D) d f := by
  refine (log_side hd f).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [heft,mul_assoc]
  · refine le_trans ?_ (row_mono _ _ (erase_subset d (Icc 1 D)))
    exact le_of_eq (sum_congr rfl fun e he =>
      (edge_mul (mem_Icc.mp (mem_of_mem_erase he)).1 d f).symm)

def Inequality (m D : ℕ) (a : ℝ) (p f : ℕ → ℕ) : Prop :=
  ∀ d ∈ Icc 1 D, p d < f d →
    (((f d-1:ℕ):ℝ) + (a+eps m)/2) * scale m ≤
      Real.log (f d).factorial + (f d:ℝ)*(4 + Real.log d) +
        75 * Real.log (scale m) + row (Icc 1 D) d f / d.totient

theorem twenty_one (hm : Deep m) (hm' : 32768 ≤ m) (h : Signal m n k a u B g)
    (R : Harmonic.Resolution (ceiling m) n u B g (basePad m k a)) :
    Inequality m (ceiling m) a (basePad m k a) (Harmonic.levels R.G (basePad m k a)) := by
  intro d hd hu
  let f := Harmonic.levels R.G (basePad m k a)
  have hc := R.padded_limits
  have hp : 0 < f d := (Nat.zero_le _).trans_lt hu
  have hD := ceiling_depth hm'
  have hf : f d ≤ Arithmetic.depth m := (hc.le d hd).trans hD
  obtain ⟨b,hb,hb',hs⟩ := hm.high_stride h.grid hp hf
  have hb'' : ceiling m ^ 4 + (f d-1)*b < n :=
    (Nat.add_le_add_right (Nat.pow_le_pow_left hD _) _).trans_lt hb'
  have hw := weighted_log hc hd hu hb'' hb R.recurrent_difference
    (h.allowance_bound hm.toSpace.toRegular hm')
  have ht := side_cost hd f
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
  have he := mul_le_mul_of_nonneg_left (stride_cost_log hp hs hb) hφ.le
  unfold heft at ht
  rw [← sub_le_iff_le_add',le_div_iff₀ hφ]
  linarith only [he,ht,hw]

end
end Arithmetic.Grid
