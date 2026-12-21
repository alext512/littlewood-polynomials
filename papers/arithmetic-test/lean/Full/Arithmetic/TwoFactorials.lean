import Arithmetic.Difference

/-! The averaged difference stride depends on the actual multiplicity,
not the full recurrence degree. This preserves the factorial term. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def sideNorm (D d : ℕ) (f : ℕ → ℕ) := ∏ z ∈ primitiveRoots d ℂ, ‖eval z (side D d f z)‖

variable {m b d D n r : ℕ} {u : ℕ → ℂ} {g : ℕ → ℤ} {p f : ℕ → ℕ} {z : ℂ}

theorem Chain.side_pos (h : Chain D p f g) (hd : d ∈ Icc 1 D) :
    0 < sideNorm D d f := by
  exact prod_pos fun _ hz => norm_pos_iff.mpr
    (side_ne hd ((mem_primitiveRoots (mem_Icc.mp hd).1).mp hz) h.le)

theorem Chain.prod_upper (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hb : D^4+(f d-1)*b < n) (hr : Recurs n ((layers D p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ spread m) :
    ((b:ℝ)^(f d-1))^d.totient ≤ sideNorm D d f * (2^(f d-1) * spread m)^d.totient := by
  have hd0 := (mem_Icc.mp hd).1
  refine (le_mul_of_one_le_right (by positivity) (h.lower hd hu)).trans ?_
  rw [← Complex.card_primitiveRoots,sideNorm,← prod_const,← prod_const,← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => by positivity) fun z hz =>
    h.diff_bound hd hu ((mem_primitiveRoots hd0).mp hz) hb hr hs

theorem Chain.log_upper (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hb : D^4+(f d-1)*b < n) (hb0 : 0 < b)
    (hr : Recurs n ((layers D p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ spread m) :
    (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * Real.log b + width m/2) ≤
      Real.log (sideNorm D d f) + (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * Real.log 2) := by
  have he := Real.log_le_log (by positivity) (h.prod_upper hd hu hb hr hs)
  rw [spread,Real.log_pow,Real.log_pow,Real.log_mul (h.side_pos hd).ne' (by positivity),
    Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at he
  linarith

theorem stride_cost_log (hr : 0 < r) (hb : block m ≤ 4*r*b) (hb0 : 0 < b) :
    ((r-1:ℕ):ℝ) * (scale m + Real.log 2) ≤
      ((r-1:ℕ):ℝ) * Real.log b + Real.log r.factorial + 4*(r:ℝ) := by
  have h0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr' := Nat.factorial_pos r
  have ht := Real.log_le_log (show (0:ℝ) < block m by exact_mod_cast block_pos m)
    (by exact_mod_cast hb : (block m:ℝ) ≤ 4 * (r:ℝ) * b)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at ht
  have hf := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp
    (r:ℝ) (by positivity) r)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hf
  unfold scale
  rw [Nat.cast_sub hr,Nat.cast_one]
  nlinarith [Real.log_nonneg h0,Real.log_two_lt_d9,Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ (r:ℝ)-1)]

theorem Deep.high_stride (hm : Deep m) (hn : InBlock m n) (hr : 0 < r) (hrD : r ≤ depth m) :
    ∃ b, 0 < b ∧ depth m^4+(r-1)*b < n ∧ block m ≤ 4*r*b := by
  let b := block m/(2*r)
  have he : r ≤ depth m^4 := hrD.trans (Nat.le_self_pow (by decide) _)
  have hb : 2*r*b ≤ block m := Nat.mul_div_le _ _
  have hs := hm.size
  have ht : block m % (2*r) + 2*r*b = block m := Nat.mod_add_div _ _
  have hx := Nat.mod_lt (block m) (by omega : 0 < 2*r)
  have hw : block m ≤ 4*r*b := by nlinarith
  refine ⟨b,?_,?_,hw⟩
  · exact Nat.div_pos (by omega) (by omega)
  · have := hn.1
    nlinarith [Nat.mul_le_mul_right b (Nat.sub_le r 1)]

def PriceBound (m : ℕ) (p f : ℕ → ℕ) :=
  ∀ d ∈ Icc 1 (depth m), p d < f d →
    (d.totient:ℝ) * (((f d-1:ℕ):ℝ) * scale m + width m/2) ≤
      (d.totient:ℝ) * (Real.log (f d).factorial + 4*(f d:ℝ)) +
        Real.log (sideNorm (depth m) d f)

theorem Chain.two_factorials (h : Chain (depth m) p f g) (hm : Deep m) (hn : InBlock m n)
    (hr : Recurs n ((layers (depth m) p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ spread m) : PriceBound m p f := by
  intro d hd hu
  have ht := (Nat.zero_le _).trans_lt hu
  obtain ⟨b,hb,hb',hs'⟩ := hm.high_stride hn ht (h.le d hd)
  have he := h.log_upper hd hu hb' hb hr hs
  have hf := mul_le_mul_of_nonneg_left (stride_cost_log ht hs' hb) (Nat.cast_nonneg (α := ℝ) d.totient)
  linarith

end
end Arithmetic
