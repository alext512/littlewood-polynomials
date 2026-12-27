import LocalXII.DecodeCount
import LocalXII.ReadProgress

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Filter
variable {n k c : ℕ} {mode : Option ℤ}

/-- Include the deterministic production of the auxiliary table, charging
one unit per rank test, digit division, code term, comparison and sign factor.
Integer lengths and the query ledger have their own bounds. -/
def Generated (n k : ℕ) (mode : Option ℤ) (bound : ℕ) :=
  Result n k mode (signAt n k mode (Decoder.build k)) ∧
  ∃ q, PairLedger n k mode (Decoder.build k) q ∧ Decoder.work k + q ≤ bound

theorem include_table (n k c : ℕ) :
    Decoder.work k + uniformSize n k ^ c ≤ uniformSize n k ^ (c+8) := by
  let z := uniformSize n k
  have two : 2 ≤ z := by unfold z uniformSize; omega
  have p : 0 < z := by omega
  have high : leastRank k ^ leastRank k ≤ z := by unfold z uniformSize; omega
  have w : Decoder.work k ≤ 10*z^3 :=
    (Decoder.work_le k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _))
  have eleven : 11 ≤ z^5 := (by decide : 11 ≤ 2^5).trans (Nat.pow_le_pow_left two _)
  have tail : 11*z^(c+3) ≤ z^(c+8) := by
    conv_rhs => rw [show c+8=5+(c+3) by omega,pow_add]
    exact Nat.mul_le_mul_right _ eleven
  apply le_trans _ tail
  have h := Nat.pow_le_pow_right p (show c ≤ c+3 by omega)
  have q := Nat.pow_le_pow_right p (show 3 ≤ c+3 by omega)
  change Decoder.work k + z^c ≤ _
  omega

theorem generated_bound (p : Universal c) (hk : 0 < k) (cond : k < Spec.T n)
    (sg : RightSign mode k) (long : (2*k:ℝ)^4716*B n k ≤ n)
    (len : Real.exp (1600*vanCost k) ≤ n) :
    Generated n k mode (uniformSize n k^(c+8)) := by
  have x := uniform_cost p hk cond sg long len
  rw [Generated,Decoder.build_eq]
  exact ⟨x.2.1,_,x,include_table n k c⟩

theorem direct_uniform :
    ∃ c : ℕ, ∀ {n k : ℕ} {mode : Option ℤ}, 0 < k → k < Spec.T n →
    RightSign mode k → (2*k:ℝ)^4716*B n k ≤ n →
    Real.exp (1600*vanCost k) ≤ n →
    ∃ b : ℕ, (b:ℝ) ≤ Real.exp (16*c*vanCost k) * ((digits n:ℝ)+3)^c ∧
      Generated n k mode b := by
  obtain ⟨c,p⟩ := double_uniform
  refine ⟨c+8,?_⟩
  intro n k mode hk cond sg long len
  exact ⟨_,by exact_mod_cast uniform_bits hk n (c+8),generated_bound p hk cond sg long len⟩

end Resources

end
end LocalXII
