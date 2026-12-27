import LocalXII.Program
import LocalXII.Advice

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open SignReserve Schedule Compression
variable {n k d D q w : ℕ} {mode : Option ℤ} {L G T₀ : ℤ[X]}
  {A δ : ℝ} {x y : Data}

set_option exponentiation.threshold 5000

theorem advice_plan (hk : 0 < k) :
    ∃ Q : ℤ[X], Relation Q (k+1) ∧ Q.natDegree + 1 ≤ advice k ∧
      ∀ n : ℕ, k < T n → (2*k:ℝ)^4716*B n k ≤ n →
      ∀ mode, RightSign mode k → Executable n k mode Q := by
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
  refine operate hk cond rel sg (inflate (a:=2100) hk long) ?_
  have step := Nat.pow_le_pow_left sq 100
  rw [← pow_mul] at step
  exact step.trans ((Nat.pow_le_pow_right (by omega : 0 < 2*k)
    (by decide : 10*100 ≤ 4716)).trans (by exact_mod_cast len))

theorem uniform_plan (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : (2*k:ℝ)^4716*B n k ≤ n)
    (cost : Real.exp (1600*vanCost k) ≤ n) : Executable n k mode (alternating (leastRank k)) := by
  obtain ⟨h,le⟩ := uniform_input k
  refine operate hk cond h sg (inflate (a:=2100) hk long) ?_
  have enough := pow_le_pow_left₀ (by positivity) (rank_size hk) 100
  rw [← Real.exp_nat_mul,show ((100:ℕ):ℝ)*(16*vanCost k) = 1600*vanCost k by ring] at enough
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 100).trans (by
    exact_mod_cast enough.trans cost)

end Spec

end
end LocalXII
