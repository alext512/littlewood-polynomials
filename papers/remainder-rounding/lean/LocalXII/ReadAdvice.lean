import LocalXII.ReadE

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

theorem PairLedger.mono (h : PairLedger n k mode L a) (le : a ≤ b) :
    PairLedger n k mode L b := by
  obtain ⟨p,r,x,y,f,g,u,c,q⟩ := h
  exact ⟨p,r,x,y,f,g,u,c,fun i hi => ⟨(q i hi).1,(q i hi).2.trans le⟩⟩

theorem digits_log (hn : 0 < n) : Real.log n ≤ (digits n:ℝ) := by
  have high : (n:ℝ) ≤ 2^digits n := by linarith [digits_full n, Nat.cast_nonneg (α:=ℝ) n]
  have h := Real.log_le_log (by positivity) high
  rw [Real.log_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

set_option exponentiation.threshold 5000 in
theorem advice_base (hk : 0 < k) (cond : k < Spec.T n) (long : (2*k:ℝ)^4716*B n k ≤ n)
    (bound : d+1 ≤ advice k) : d+digits n+2 ≤ (digits n+2)^28 := by
  have hn : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h,Spec.T] at cond
    omega
  have req : required k 0 n ≤ n := by
    apply max_le long
    norm_num
  have low := (log_guard hk req).trans (pow_le_pow_left₀ (Real.log_natCast_nonneg n)
    (digits_log hn) 2)
  have size : k ≤ (digits n+2)^2 :=
    (show k ≤ (digits n)^2 by exact_mod_cast low).trans (Nat.pow_le_pow_left (by omega) _)
  let r := digits n + 2
  have head : 2*k ≤ r^3 := by
    rw [show 3=2+1 by rfl,pow_succ']
    exact Nat.mul_le_mul (by unfold r; omega) size
  have p := Nat.pow_le_pow_left head 9
  rw [← pow_mul] at p
  have f : d ≤ r^27 := (Nat.le_succ d).trans (bound.trans ((advice_coarse hk).trans p))
  have g : r ≤ r^27 := by simpa using Nat.pow_le_pow_right (by unfold r; omega : 0 < r) (by decide : 1 ≤ 27)
  have u := Nat.add_le_add f g
  rw [← two_mul] at u
  rw [add_assoc,show 28=27+1 by rfl,pow_succ']
  exact u.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ digits n+2))

set_option exponentiation.threshold 5000 in
theorem advice_cost :
    ∃ c : ℕ, ∀ k : ℕ, 0 < k →
      ∃ L : ℤ[X], Relation L (k+1) ∧ L.natDegree + 1 ≤ advice k ∧
        ∀ n : ℕ, k < Spec.T n → (2*k:ℝ)^4716*B n k ≤ n →
        ∀ mode, RightSign mode k → PairLedger n k mode L ((digits n+2)^c) := by
  obtain ⟨c,p⟩ := double_uniform
  refine ⟨28*c,?_⟩
  intro k hk
  obtain ⟨Q,rel,hq⟩ := collision_bins (advice_room hk)
  have size : 0 < advice k := by unfold advice; have := digits_pos k; positivity
  have two : 2 ≤ 2*k := by omega
  have sq : 2*Q.natDegree ≤ (2*k)^10 := by
    rw [show 10=9+1 by decide,pow_succ']
    exact Nat.mul_le_mul two ((hq.trans (Nat.sub_le _ _)).trans (advice_coarse hk))
  refine ⟨Q,rel,by omega,?_⟩
  intro n cond long mode sg
  have len : (2*k:ℝ)^4716 ≤ n :=
    (le_mul_of_one_le_right (by positivity) (B_one n hk).le).trans long
  rw [pow_mul]
  refine PairLedger.mono (pair_scaled p hk cond rel sg (inflate (a:=2100) hk long) ?_)
    (Nat.pow_le_pow_left (advice_base hk cond long (by omega)) _)
  have step := Nat.pow_le_pow_left sq 100
  rw [← pow_mul] at step
  exact step.trans ((Nat.pow_le_pow_right (by omega : 0 < 2*k)
    (by decide : 10*100 ≤ 4716)).trans (by exact_mod_cast len))

end Resources

end
end LocalXII
