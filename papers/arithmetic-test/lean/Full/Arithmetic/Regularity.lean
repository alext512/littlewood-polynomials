import Arithmetic.Charge

/-! Common polynomial bounds for the signal and its first and second
differences, uniform in every sublist and in the residue. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

structure SmoothTest (A : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 ≤ A
  lip : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |g x - g y| ≤ A * |x-y|
  delta : ∀ x h : ℝ, 0 ≤ h → h ≤ 1/2 → h ≤ x → x+h ≤ 1 →
    |(g (x+h) - g x) - (g x - g (x-h))| ≤ A * h^2

variable {m k n : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {x y h A : ℝ}

theorem absorb_const {i j : ℕ} {c : ℝ} (hm : 64 ≤ m) (hc : c ≤ 64^i) (hj : i+j ≤ n) :
    c * (m:ℝ)^j ≤ (m:ℝ)^n := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have he := hc.trans (pow_le_pow_left₀ (by norm_num) hm' i)
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (m:ℝ)^j)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith : 1 ≤ (m:ℝ)) hj

theorem signal_cost (hm : 64 ≤ m) :
    (↑(m^14:ℕ) * condition (m^14) ≤ (m:ℝ)^200) ∧
    (↑(m^14:ℕ) * (smoothCost (m^14) * condition (m^14)) ≤ (m:ℝ)^200) ∧
    (↑(m^14:ℕ) * (2 * smoothCost (m^14)^2 * condition (m^14)) ≤ (m:ℝ)^200) := by
  have hh := smoothCost_le (pow_pos (show 0 < m by omega) 14)
  have hc := (smoothCost_pos (m^14)).le
  have he : 0 ≤ condition (m^14) := by unfold condition; positivity
  refine ⟨?_,?_,?_⟩
  · unfold condition
    push_cast
    convert absorb_const (i := 2) (j := 70) (n := 200) hm (by norm_num : (4096:ℝ) ≤ _) (by decide)
      using 1
    ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh he) (Nat.cast_nonneg _)).trans ?_
    unfold condition
    push_cast
    convert absorb_const (i := 3) (j := 112) (n := 200) hm
      (by norm_num : (196608:ℝ) ≤ _) (by decide) using 1
    ring
  · have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hh 2) (by norm_num : (0:ℝ) ≤ 2)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' he) (Nat.cast_nonneg _)).trans ?_
    unfold condition
    push_cast
    convert absorb_const (i := 5) (j := 154) (n := 200) hm
      (by norm_num : (18874368:ℝ) ≤ _) (by decide) using 1
    ring

theorem Roster.signal_sum (hs : Roster m k s) (ht : t ⊆ s)
    (u : ℂ → ℂ) (j : ℕ) (hA : 0 ≤ A) (hu : ∀ z ∈ nodes s, ‖u z‖ ≤ A) :
    ‖∑ z ∈ nodes t, z^j * u z‖ ≤ ↑(m^14:ℕ) * A := by
  have h : (nodes t).card ≤ m^14 := (card_le_card (nodes_mono ht)).trans hs.node_count
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ A ?_).trans ?_
  · intro z hz
    rw [norm_mul,norm_pow,node_unit hz,one_pow,one_mul]
    exact hu _ (nodes_mono ht hz)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hA

theorem Scaled.norm (hq : Scaled m k s Q) (hs : Roster m k s) (ht : t ⊆ s)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (j : ℕ) : ‖signal t Q x j‖ ≤ (m:ℝ)^200 :=
  (hs.signal_sum ht (fun z => eval (x:ℂ) (Q z)) j (by unfold condition; positivity)
    (fun z hz => hq.bounded z hz x hx)).trans (signal_cost hs.room.1).1

theorem Scaled.deg (hq : Scaled m k s Q) (hs : Roster m k s) (z : ℂ) (hz : z ∈ nodes s) :
    (Q z).natDegree ≤ m^14 :=
  (hq.degree z hz).trans ((family_spectrum hs.room hs.bound hs.sub).degree ⟨z,hz⟩)

theorem Scaled.lip (hq : Scaled m k s Q) (hs : Roster m k s) (ht : t ⊆ s)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    ‖signal t Q x j - signal t Q y j‖ ≤ (m:ℝ)^200 * |x-y| := by
  have hh := smoothCost_pos (m^14)
  simp only [signal,← sum_sub_distrib,← mul_sub]
  refine (hs.signal_sum ht _ _ ?_ (fun z hz =>
    (hq.bounded z hz).lip (hq.deg hs z hz) hx hy)).trans ?_
  · unfold condition
    positivity
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (signal_cost hs.room.1).2.1 (abs_nonneg _)

theorem Scaled.delta (hq : Scaled m k s Q) (hs : Roster m k s) (ht : t ⊆ s)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hx : h ≤ x) (hx' : x+h ≤ 1) (j : ℕ) :
    ‖(signal t Q (x+h) j - signal t Q x j) - (signal t Q x j - signal t Q (x-h) j)‖ ≤
      (m:ℝ)^200 * h^2 := by
  simp only [signal,← sum_sub_distrib,← mul_sub]
  refine (hs.signal_sum ht _ _ ?_ (fun z hz =>
    (hq.bounded z hz).delta (hq.deg hs z hz) hh hh' hx hx')).trans ?_
  · unfold condition
    positivity
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (signal_cost hs.room.1).2.2 (sq_nonneg _)

theorem Scaled.smooth (hq : Scaled m k s Q) (hs : Roster m k s) (ht : t ⊆ s) (j : ℕ) :
    SmoothTest ((m:ℝ)^200) (fun x => (signal t Q x j).re) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x hx y hy
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hq.lip hs ht hx hy j)
  · intro x h hh hh' hx hx'
    rw [← Complex.sub_re,← Complex.sub_re,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hq.delta hs ht hh hh' hx hx' j)

end
end Arithmetic
