import LocalXII.ReadUniform

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Backend Circuit
variable {n d k D w r s b t u v a q i : ℕ} {e : Entry} {l : Book} {x y : Data} {mode : Option ℤ}
    {L G T P : ℤ[X]} {A δ : ℝ} {oracle : ℕ → Vec G} {m : ℕ → ℕ} {U : ℕ → ℤ} {W : ℕ → ℝ}
open Filter

theorem tiny {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log ((digits n:ℝ)+3) ≤ ε * Real.log n := by
  have large := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large.eventually (eventually_ge_atTop (1:ℝ)),log_digits,
    large.eventually (log_small (t:=ε/2) (by positivity))] with n hl h s
  change (1:ℝ) ≤ Real.log n at hl
  change Real.log (Real.log n) ≤ _ * Real.sqrt (Real.log n) at s
  have j := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at j
  have u := s.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : Real.sqrt (Real.log n) ≤ Real.log n) (by positivity))
  norm_num at j
  linarith

theorem uniform_tiny {ε : ℝ} (p : 0 < ε) (c : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      vanCost k ≤ η*Real.log n →
      Real.exp (1600*vanCost k) ≤ n ∧
      (uniformSize n k:ℝ)^c ≤ Real.exp (ε*Real.log n) := by
  let η := min (ε/(17*(c+1))) (1/1600)
  have pe : 0 < η := by unfold η; positivity
  have small : 1600*η ≤ 1 := by linarith [show η ≤ 1/1600 from min_le_right _ _]
  have pay : 17*c*η ≤ ε := by
    have le := (le_div_iff₀ (by positivity : 0 < 17*((c:ℝ)+1))).mp
      (show η ≤ ε/(17*((c:ℝ)+1)) from min_le_left _ _)
    linarith
  refine ⟨η,pe,?_⟩
  filter_upwards [tiny pe,eventually_gt_atTop 0] with n bd hn k hk h
  have l := Real.log_natCast_nonneg n
  constructor
  · rw [← Real.le_log_iff_exp_le (by positivity : 0 < (n:ℝ))]
    linarith [mul_le_mul_of_nonneg_right small l]
  · apply (uniform_bits hk n c).trans
    have z : ((digits n:ℝ)+3)^c = Real.exp (c * Real.log ((digits n:ℝ)+3)) := by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    rw [z,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) c),
      mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α:=ℝ) c),mul_le_mul_of_nonneg_right pay l]

set_option exponentiation.threshold 5000 in
theorem slow_cost (seq : ℕ → ℕ) (large : ∀ᶠ n in atTop, 0 < seq n)
    (slow : Asymptotics.IsLittleO atTop (fun n => (seq n : ℝ))
      (fun n => (Real.log n / Real.log (Real.log n))^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, seq n < Spec.T n →
      (2*seq n:ℝ)^4716*B n (seq n) ≤ n →
      ∀ mode, RightSign mode (seq n) →
      ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * Real.log n) ∧
        PairLedger n (seq n) mode (alternating (leastRank (seq n))) bound := by
  intro ε pos
  obtain ⟨c,p⟩ := double_uniform
  obtain ⟨η,pe,t⟩ := uniform_tiny pos c
  filter_upwards [large,t,(sublinear seq large slow).bound pe] with n hk h v cond long mode sg
  rw [Real.norm_eq_abs,abs_of_nonneg (van_pos hk),Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg n)] at v
  obtain ⟨sc,amount⟩ := h _ hk v
  exact ⟨_,by exact_mod_cast amount,uniform_cost p hk cond sg long sc⟩

end Resources

end
end LocalXII
