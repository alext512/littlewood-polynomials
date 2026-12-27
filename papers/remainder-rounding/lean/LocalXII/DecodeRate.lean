import LocalXII.DecodeUniform

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Filter
variable {n k c : ℕ} {mode : Option ℤ}

theorem generated_slow (seq : ℕ → ℕ) (large : ∀ᶠ n in atTop, 0 < seq n)
    (slow : Asymptotics.IsLittleO atTop (fun n => (seq n : ℝ))
      (fun n => (Real.log n / Real.log (Real.log n))^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, seq n < Spec.T n →
      (2*seq n:ℝ)^4716*B n (seq n) ≤ n →
      ∀ mode, RightSign mode (seq n) →
      ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * Real.log n) ∧
        Generated n (seq n) mode bound := by
  intro ε pos
  obtain ⟨c,p⟩ := double_uniform
  obtain ⟨η,pe,t⟩ := uniform_tiny pos (c+8)
  filter_upwards [large,t,(sublinear seq large slow).bound pe] with n hk h v cond long mode sg
  rw [Real.norm_eq_abs,abs_of_nonneg (van_pos hk),Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg n)] at v
  obtain ⟨sc,amount⟩ := h _ hk v
  exact ⟨_,by exact_mod_cast amount,generated_bound p hk cond sg long sc⟩

theorem generated_progression {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ endpoint a b j →
      k < Spec.T (a*b^j) ∧ logB (a*b^j) k = k*rho a b ∧
      (2*k:ℝ)^4716 * B (a*b^j) k ≤ (a*b^j:ℕ) ∧
      ∀ mode, RightSign mode k →
      ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * along a b j) ∧
        Generated (a*b^j) k mode bound := by
  obtain ⟨c,p⟩ := double_uniform
  obtain ⟨η,pe,t⟩ := uniform_tiny pos (c+8)
  have up := grows ha (by omega : 1 < b)
  filter_upwards [up.eventually t,progression ha hb even pe] with j h v k hk low
  obtain ⟨cond,eq,long,small,-,-⟩ := v k hk low
  obtain ⟨sc,amount⟩ := h k hk small
  refine ⟨cond,eq,long,fun mode sg => ?_⟩
  refine ⟨_,?_,generated_bound p hk cond sg long sc⟩
  exact_mod_cast amount

end Resources

end
end LocalXII
