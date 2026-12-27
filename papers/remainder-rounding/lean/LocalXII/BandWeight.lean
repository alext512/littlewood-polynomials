import LocalXII.Expenses
import LocalXII.Coin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem core_control (hs : s ∈ Icc 1 D) (count : ∑ i ∈ Icc 1 D, g i ≤ D) :
    Controlled (boxes s D g 1) (D^3) 1 := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have ok (t) (ht : t ∈ Icc 1 D) :
      Controlled (window (1:ℂ) (s*t) ^ g t) (g t * D^2) 1 := by
    have wt := window_control (by norm_num : ‖(1:ℂ)‖ = 1) (Nat.mul_pos pos (mem_Icc.mp ht).1)
    have h := wt.mono (by rw [sq]; exact Nat.mul_le_mul le (mem_Icc.mp ht).2 : s*t ≤ D^2) le_rfl
    simpa only [one_pow] using h.pow (g t)
  have h := product_control _ _ _ ok
  rw [← sum_mul] at h
  exact h.mono (by rw [show D^3 = D*D^2 by ring]; exact Nat.mul_le_mul_right _ count) le_rfl

theorem core_height (hs : s ∈ Icc 1 D) (count : ∑ i ∈ Icc 1 D, g i ≤ D) :
    Height 0 (core s D g) := by
  have one : CoeffBound (1:ℂ[X]) 1 := by
    intro i
    rw [coeff_one]
    split <;> simp
  have e := (core_control hs count).coeff _ _ one
  rw [mul_one,mul_one,← core_map] at e
  intro i
  have p := e i
  rw [coeff_map] at p
  change ‖((core s D g).coeff i:ℂ)‖ ≤ 1 at p
  simpa only [Complex.norm_real,Real.norm_eq_abs,pow_zero] using p

theorem scaled_weight (hs : s ∈ Icc 1 D) (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (hj : j ≤ D) (hn : 2 ≤ n) (i t : ℕ) :
    let a := Compression.weight s D j g i t / ((n/2:ℕ):ℝ)
    |a| ≤ 2^D ∧ Whole (boxDiv s D g * (n/2)) a := by
  have two : 0 < n/2 := by omega
  have u := core_height hs count t
  rw [pow_zero] at u
  constructor
  · rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((n/2:ℕ):ℝ))]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast two)).trans ?_
    rw [Compression.weight,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (j.choose i:ℝ))]
    exact (mul_le_of_le_one_right (by positivity) u).trans ((choose_low _ _).trans (cheaper hj))
  · apply Whole.divide _ two
    have e := core_scale (mem_Icc.mp hs).1 D g t
    have h := integer 1 ((-1:ℤ)^(i+j)*(j.choose i:ℤ))
    rw [show (boxDiv s D g) = 1*boxDiv s D g by simp]
    simpa [Compression.weight] using h.mul e

def ampBits (b D : ℕ) := (D+(b+1)+mapBits D D)+D+D

theorem amp_bound (hs : s ∈ Icc 1 D) (bh : Height (b+1) A) (bd : A.natDegree ≤ D)
    (hz : 0 < u) (j i : ℕ) : |Compression.amplitude s j u A i| ≤ 2^ampBits b D := by
  have h := (bh.hasse bd j).rem (cycle hs) ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans bd))
  rw [Polynomial.map_cyclotomic] at h
  have hh : Height (D+(b+1)+mapBits D D) (shadow s j A) := h
  have t (r : ℕ) : |(traceInt s r:ℝ)| ≤ 2^D := by
    have le : |(traceInt s r:ℝ)| ≤ s := by exact_mod_cast trace_size (mem_Icc.mp hs).1 r
    have sn : (s:ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hs).2
    exact (le.trans sn).trans (by exact_mod_cast Nat.lt_two_pow_self (n:=D) |>.le)
  rw [Compression.amplitude,abs_div,abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)^j)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast hz))).trans ?_
  unfold traces
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [ampBits,pow_add _ _ D,mul_comm]
  generalize j+(s-i%s) = m
  have ub := show ∀ v ∈ range s.totient,
      |(shadow s j A).coeff v * (traceInt s (v+m):ℝ)| ≤ 2^(D+(b+1)+mapBits D D+D) from by
    intro v _
    rw [abs_mul,pow_add]
    exact mul_le_mul (hh _) (t _) (abs_nonneg _) (by positivity)
  apply (sum_le_sum ub).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (one_totient hs) (by positivity)

end Cost

end
end LocalXII
