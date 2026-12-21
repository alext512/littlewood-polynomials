import Sw.Alignment
import Sw.MainCycle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]}

theorem power_price (p : ℕ) (h : 0 < p) : p ≤ 2^(p-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 1 j,Nat.add_sub_cancel]
  exact Nat.lt_two_pow_self

theorem factor_average (a : Nat.Prime v.1) : Average (factor v) := by
  rw [factor,idx,phi_layer a]
  exact Average.layer a.pos _

theorem factor_price (a : Nat.Prime v.1) :
    (factor v).eval 1 ≤ 2^(idx v).totient := by
  have g : v.1-1 ≤ (idx v).totient := by
    rw [idx,Nat.totient_prime_pow a (Nat.succ_pos v.2),Nat.succ_sub_one]
    exact Nat.le_mul_of_pos_left _ (pow_pos a.pos _)
  rw [factor,idx,phi_layer a,layer_eval]
  exact_mod_cast (power_price v.1 a.pos).trans (Nat.pow_le_pow_right (by decide) g)

theorem Frame.cycle_average (s : Frame) : Average s.cycle :=
  Average.prod (fun _ h => (factor_average (Frame.member.mp h).1).pow _)

theorem Frame.cycle_value (s : Frame) :
    s.cycle.eval 1 ≤ 2^(2*s.U^2) := by
  rw [Frame.cycle,Frame.mult,eval_prod]
  calc
    _ ≤ ∏ _ ∈ s.tests, (2:ℤ)^(2*s.U) := by
      refine prod_le_prod ?_ ?_
      · intro w hw
        exact (Average.pow (factor_average (Frame.member.mp hw).1) _).1.le
      intro w hw
      have p := (Frame.member.mp hw).1
      rw [eval_pow]
      apply (pow_le_pow_left₀ (factor_average p).1.le (factor_price p) _).trans
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by decide) (Frame.margin hw)
    _ = (2:ℤ)^(2*s.U*s.tests.card) := by rw [prod_const,←pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by decide) ((Nat.mul_le_mul_left _ s.card).trans
      (le_of_eq (by ring)))

theorem Frame.smooth_peak (s : Frame) (r d : ℕ) :
    Peak ((X^d-1)^r * s.cycle) (2^r * 2^(2*s.U^2)) := by
  have peak : Peak s.cycle (2^(2*s.U^2)) := by
    have e : Peak (1:ℤ[X]) 1 := by simpa [layer] using flat 1
    have g := s.cycle_average.2 1 1 zero_le_one e
    rw [mul_one,mul_one] at g
    exact fun j => (g j).trans s.cycle_value
  exact peak.diff (by positivity) d r

end
end Shortest.Frequency
