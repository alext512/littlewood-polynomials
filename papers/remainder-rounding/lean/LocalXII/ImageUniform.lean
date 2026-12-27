import LocalXII.ImageAcceptance

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Spec Resources

set_option exponentiation.threshold 5000 in
theorem perOrder :
    ∃ c : ℕ, ∀ k : ℕ, 0 < k →
      ∃ L : ℤ[X], Relation L (k+1) ∧ L.natDegree + 1 ≤ advice k ∧
        ∀ n : ℕ, k < Spec.T n → (2*k:ℝ)^4716*B n k ≤ n →
        ∀ mode, RightSign mode k →
          Returns n k mode L ∧ PairLedger n k mode L ((digits n+2)^c) := by
  obtain ⟨c,bound⟩ := advice_cost
  refine ⟨c,?_⟩
  intro k hk
  obtain ⟨L,rel,small,all⟩ := bound k hk
  refine ⟨L,rel,small,?_⟩
  intro n cond long mode sg
  have p := all n cond long mode sg
  have len : (2*k:ℝ)^4716 ≤ n :=
    (le_mul_of_one_le_right (by positivity) (B_one n hk).le).trans long
  have sq : 2*L.natDegree ≤ (2*k)^10 := by
    rw [show 10=9+1 by decide,pow_succ']
    exact Nat.mul_le_mul (by omega) ((Nat.le_of_succ_le small).trans (advice_coarse hk))
  have step := Nat.pow_le_pow_left sq 100
  rw [← pow_mul] at step
  have ok := step.trans ((Nat.pow_le_pow_right (by omega : 0 < 2*k)
    (by decide : 10*100 ≤ 4716)).trans (show (2*k)^4716 ≤ n by exact_mod_cast len))
  exact ⟨enough hk cond long ok p,p⟩

set_option exponentiation.threshold 5000 in
theorem uniform :
    ∃ c : ℕ, ∀ {n k : ℕ} {mode : Option ℤ}, 0 < k → k < Spec.T n →
    RightSign mode k → (2*k:ℝ)^4716*B n k ≤ n →
    Real.exp (1600*vanCost k) ≤ n →
    Returns n k mode (Decoder.build k) ∧
      ∃ b : ℕ, (b:ℝ) ≤ Real.exp (16*c*vanCost k) * ((digits n:ℝ)+3)^c ∧
        Generated n k mode b := by
  obtain ⟨c,h⟩ := direct_uniform
  refine ⟨c,?_⟩
  intro n k mode hk cond sg long len
  obtain ⟨t,lt,p⟩ := h hk cond sg long len
  obtain ⟨q,z,-⟩ := p.2
  refine ⟨enough hk cond long ?_ z,t,lt,p⟩
  have le := (uniform_input k).2
  have v := pow_le_pow_left₀ (by positivity) (rank_size hk) 100
  rw [← Real.exp_nat_mul,show ((100:ℕ):ℝ)*(16*vanCost k) = 1600*vanCost k by ring] at v
  rw [Decoder.build_eq]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 100).trans (by exact_mod_cast v.trans len)

end Reader

end
end LocalXII
