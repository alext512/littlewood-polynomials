import LocalXII.AdviceSparse
import LocalXII.DecodeRate

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

open Filter

set_option exponentiation.threshold 5000 in
theorem slow (seq : ℕ → ℕ) (large : ∀ᶠ n in atTop, 0 < seq n)
    (low : Asymptotics.IsLittleO atTop (fun n => (seq n : ℝ))
      (fun n => (Real.log n / Real.log (Real.log n))^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, seq n < Spec.T n →
      (2*seq n:ℝ)^4716*B n (seq n) ≤ n →
      ∀ mode, RightSign mode (seq n) →
      Reader.Returns n (seq n) mode (Decoder.build (seq n)) ∧
        ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * Real.log n) ∧ Generated n (seq n) mode bound := by
  intro ε pos
  obtain ⟨_,r⟩ := Reader.uniform
  obtain ⟨η,pe,t⟩ := uniform_tiny pos 1
  filter_upwards [generated_slow seq large low ε pos,large,t,(sublinear seq large low).bound pe]
    with n g hk h v cond len mode sg
  rw [Real.norm_eq_abs,abs_of_nonneg (van_pos hk),Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg n)] at v
  exact ⟨(r hk cond sg len (h _ hk v).1).1,g cond len mode sg⟩

set_option exponentiation.threshold 5000 in
theorem progressions :
    ∃ c : ℕ, ∃ t : ∀ k, Tape (advice k), ∀ a b : ℕ, 0 < a → 0 < b → 2 ∣ b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ endpoint a b j →
      let n := a*b^j
      k < Spec.T n ∧ logB n k = k*rho a b ∧
      ∀ mode, RightSign mode k →
        Report n k mode (t k) 0 (input n^c) ∧
        Reader.Returns n k mode (Decoder.build k) ∧
        ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * along a b j) ∧ Generated n k mode bound := by
  obtain ⟨c,hc⟩ := single_string
  choose! t ht using hc
  obtain ⟨_,r⟩ := Reader.uniform
  refine ⟨c,t,?_⟩
  intro a b ha hb even ε pos
  filter_upwards [progression ha hb even pos,generated_progression ha hb even pos]
    with j h g k hk low
  obtain ⟨cond,eq,len,_,v,_⟩ := h k hk low
  exact ⟨cond,eq,fun mode sg =>
    ⟨(ht k hk).2 _ cond len mode sg,(r hk cond sg len v).1,(g k hk low).2.2.2 mode sg⟩⟩

end Advice

end
end LocalXII
