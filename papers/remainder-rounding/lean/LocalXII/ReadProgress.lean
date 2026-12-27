import LocalXII.ReadSlow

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

theorem grows {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    Tendsto (fun j : ℕ => a*b^j) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop t] with j h
  have up : j < b^j := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left hb _)
  exact (h.trans up.le).trans (Nat.le_mul_of_pos_left _ ha)

set_option exponentiation.threshold 5000 in
theorem progression_cost {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ endpoint a b j →
      k < Spec.T (a*b^j) ∧ logB (a*b^j) k = k*rho a b ∧
      (2*k:ℝ)^4716 * B (a*b^j) k ≤ (a*b^j:ℕ) ∧
      ∀ mode, RightSign mode k →
      ∃ bound : ℕ, (bound:ℝ) ≤ Real.exp (ε * along a b j) ∧
        PairLedger (a*b^j) k mode (alternating (leastRank k)) bound := by
  obtain ⟨c,p⟩ := double_uniform
  obtain ⟨η,pe,t⟩ := uniform_tiny pos c
  have up := grows ha (by omega : 1 < b)
  filter_upwards [up.eventually t,progression ha hb even pe] with j h v k hk low
  obtain ⟨cond,eq,long,small,-,-⟩ := v k hk low
  obtain ⟨sc,amount⟩ := h k hk small
  refine ⟨cond,eq,long,fun mode sg => ?_⟩
  refine ⟨_,?_,uniform_cost p hk cond sg long sc⟩
  exact_mod_cast amount

end Resources

end
end LocalXII
