import Sw.Survey

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {s : Frame} {n k q G m : ℕ} {u c : Seq ℝ}
    {g : Seq ℤ} {bad : Finset ℕ}

theorem Survey.small (t : Survey s k n G) : fine G n ≤ ((2:ℝ)^G)⁻¹ := by
  rw [fine,←one_div,←one_div]
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) t.log_min)

theorem Survey.tiny (t : Survey s k n G) : ((↑(2^88:ℕ)):ℝ)*((2:ℝ)^G)⁻¹ < 1 := by
  rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_lt_pow_right₀ (by norm_num) (by have := t.lower; omega)

theorem Survey.near (t : Survey s k n G) (pq : 0 < q) (dv : q ∣ s.Q)
    (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2)
    (sub : bad ⊆ range n) (low : 32*(2^88)^3*bad.card ≤ n)
    (allowed : surplus n u bad ≤ account n) :
    (∀ i < n, |u i| ≤ fine G n) ∧
    ∃ U : Seq ℝ, (∀ i < n, U i = u i) ∧ act (s.complete k) U = 0 := by
  have pq' := (Nat.le_of_dvd s.qpos dv).trans t.period
  obtain ⟨A,b⟩ := blade_exists k q pq pq' t.degree
  have slack := fine_cost t.lower t.upper t.length t.positive
  have pos := t.positive
  have hp : 0 ≤ fine G n := by unfold fine; positivity
  have sz := t.wide
  refine ⟨off_small b p f near ((by decide : 4*2^88 ≤ 12*(2^88)^4).trans sz) sub low allowed hp slack,?_⟩
  have slack' := slack.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp t.small 2)
    (Nat.cast_nonneg n))
  obtain ⟨U,μ,h,_,l,x⟩ := characterize b t.first pq (le_trans pq' (by decide)) (le_trans t.degree (by decide))
      sz p f near sub low allowed slack' t.tiny
  exact ⟨U,h,act_kill (t.primes q dv μ l) x⟩

end
end Shortest.Frequency
