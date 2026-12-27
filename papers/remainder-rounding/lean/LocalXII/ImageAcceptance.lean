import LocalXII.ImageE
import LocalXII.DecodeUniform

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Spec Resources
variable {a : ℕ}

def Returns (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) :=
  Result n k mode (evaluate refQuery refDet n k mode L) ∧
  ∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
    test Q F n k mode L = some (evaluate refQuery refDet n k mode L) ∧
    evaluate Q F n k mode L = evaluate refQuery refDet n k mode L

set_option exponentiation.threshold 5000 in
theorem enough (hk : 0 < k) (cond : k < Spec.T n)
    (len : (2*k:ℝ)^4716*B n k ≤ n) (deg : (2*L.natDegree)^100 ≤ n)
    (p : PairLedger n k mode L a) : Returns n k mode L := by
  let D := max (D₀ k) L.natDegree
  have n₀ := (large_first hk (inflate (a:=2100) hk len)).2
  have cap : (2*D)^100 ≤ n := by
    rcases max_choice (D₀ k) L.natDegree with e|e
    · simpa only [D,e] using n₀
    · simpa only [D,e] using deg
  rw [mul_pow] at cap
  have pos : 0 < D := (by decide : 0 < 2).trans_le ((D₀_two hk).trans (le_max_left _ _))
  have long := (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
    (Nat.pow_le_pow_right pos (by decide : 7 ≤ 100))).trans cap
  refine ⟨(accept refQuery_exact refDet_exact hk cond long p).2,?_⟩
  intro Q F cq f
  rw [evaluate_eq refQuery_exact refDet_exact hk long p]
  exact ⟨(accept cq f hk cond long p).1,evaluate_eq cq f hk long p⟩

set_option exponentiation.threshold 5000 in
theorem partE :
    ∃ c : ℕ, ∀ {n k : ℕ} {mode : Option ℤ} {L : ℤ[X]},
      0 < k → k < Spec.T n → Relation L (k+1) → RightSign mode k →
      required k L.natDegree n ≤ n →
      Returns n k mode L ∧ PairLedger n k mode L ((L.natDegree + digits n + 2)^c) := by
  obtain ⟨c,bound⟩ := two_bound
  refine ⟨c,?_⟩
  intro n k mode L hk cond rel sg long
  have p := bound hk cond rel sg long
  obtain ⟨len,deg⟩ := max_le_iff.mp long
  have lb : (2*L.natDegree)^4716 ≤ n := by exact_mod_cast deg
  have size := (Nat.succ_pos k).trans_le (length_min rel)
  exact ⟨enough hk cond len ((Nat.pow_le_pow_right (by omega : 0 < 2*L.natDegree)
    (by decide : 100 ≤ 4716)).trans lb) p,p⟩

end Reader

end
end LocalXII
