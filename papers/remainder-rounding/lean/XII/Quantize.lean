import XII.PeriodChoice

/-! The integer u, α and their one-sided allowance in B §3. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

def rounds (n k t : ℕ) (τ : ℝ) :=
  ⌊(1-2*τ)*n / (2*t*(payment n k t:ℝ))⌋₊

def units (n k t : ℕ) (τ : ℝ) := 2*payment n k t*rounds n k t τ

def intensity (n k t : ℕ) (τ : ℝ) := t*(units n k t τ:ℝ)/n

variable {P Q n k d L r Z z t : ℕ} {a A ε γ τ : ℝ}

structure Quantized (n k t : ℕ) (τ : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1/8
  lower : 1-3*τ ≤ intensity n k t τ
  upper : intensity n k t τ ≤ 1-2*τ

theorem Quantized.range (h : Quantized n k t τ) :
    0 ≤ intensity n k t τ ∧ intensity n k t τ ≤ 1 := by
  constructor <;> linarith [h.lower,h.upper,h.pos,h.small]

theorem quantize (hn : 0 < n) (ht : 0 < t) (hτ : 0 < τ) (hs : τ ≤ 1/8)
    (hu : 2*t*(payment n k t:ℝ) ≤ τ*n) : Quantized n k t τ := by
  have hp := payment_pos n k t
  have hv : 0 < 2*t*(payment n k t:ℝ) := by positivity
  have hh : 0 ≤ (1-2*τ)*n / (2*t*(payment n k t:ℝ)) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hv.le
  have h1 := (le_div_iff₀ hv).mp (Nat.floor_le hh)
  have h2 := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one ((1-2*τ)*n / (2*t*(payment n k t:ℝ))))
  refine ⟨hτ,hs,?_,?_⟩
  · rw [intensity,le_div_iff₀ (by positivity)]
    unfold units rounds
    push_cast
    linarith only [h2,hu]
  rw [intensity,div_le_iff₀ (by positivity)]
  unfold units rounds
  push_cast
  linarith only [h1]

theorem Family.quantized (h : Family P Q) (hg : 0 < γ) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ,
      Companion P Q r (sites P Q r) (demand Q r) (horizon r) t →
      Quantized (sites P Q r) (demand Q r) t (tolerance (sites P Q r) r γ) := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.tiny γ |>.eventually (ge_mem_nhds (show (0:ℝ)<1/8 by norm_num)),
    h.level_small (43+16*A) hg] with r hs hl
  intro t ht
  have hn := sites_pos P Q r
  have hp := ht.pos_t
  have hv := payment_pos (sites P Q r) (demand Q r) t
  refine quantize hn hp (by unfold tolerance; positivity) hs ?_
  rw [tolerance,div_mul_cancel₀ _ (by positivity),← Real.log_le_log_iff (by positivity)
    (Real.exp_pos _),Real.log_mul (by positivity) (by positivity),Real.log_mul
    (by norm_num : (2:ℝ) ≠ 0) (by positivity),Real.log_exp]
  have hu : Real.log t ≤ 2*level (demand Q r) :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp ht.idx).2)).trans
      (log_four ht.pos)
  linarith only [ht.t_price hA,hu,hl,level_lb ht.pos]

theorem intensity_identity (hn : 0 < n) (ht : t ∣ n) (k : ℕ) (τ : ℝ) :
    intensity n k t τ * (↑(n/t:ℕ):ℝ) = units n k t τ := by
  rw [intensity,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  have he : (t:ℝ) * (↑(n/t:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' ht
  linear_combination (units n k t τ:ℝ)*he

end
end XII
