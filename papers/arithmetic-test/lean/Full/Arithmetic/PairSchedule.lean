import Arithmetic.ShiftCost
import Residues.Formula

/-! The exact single and pair schedule is short even if the product
of all the discarded primes is larger than the word. -/
namespace Arithmetic.ContinuousTime
open Finset
noncomputable section

theorem schedule_length (D : Finset ℕ) :
    (Residues.schedule D).length ≤ D.card + D.card^2 := by
  rw [Residues.schedule,List.length_append,length_toList,List.length_flatMap]
  apply Nat.add_le_add_left
  apply le_trans (List.sum_le_card_nsmul _ D.card ?_)
  · simp [sq]
  · intro j hj
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hj
    rw [List.length_map,← length_toList D]
    exact List.length_filter_le _ _

theorem schedule_size {m : ℕ} {D : Finset ℕ} (hm : 1 ≤ m)
    (hc : D.card ≤ m^5) (hs : ∀ p ∈ D, p ≤ m^5) :
    (Residues.schedule D).sum ≤ 2*m^20 := by
  apply le_trans (List.sum_le_card_nsmul _ (m^10) ?_)
  · rw [smul_eq_mul]
    have h : (Residues.schedule D).length ≤ 2*m^10 := by
      refine (schedule_length D).trans ?_
      rw [two_mul,show 10 = 5 * 2 by rfl,pow_mul]
      exact Nat.add_le_add (hc.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) (Nat.pow_le_pow_left hc _)
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  · intro j hj
    rcases Residues.mem_schedule.mp hj with h|⟨p,hp,q,hq,_,rfl⟩
    · exact (hs j h).trans (Nat.pow_le_pow_right hm (by decide))
    · exact (Nat.mul_le_mul (hs p hp) (hs q hq)).trans_eq (by ring)

structure Plan (n J : ℕ) (D R : Finset ℕ) (F : Profile) (g : ℕ → ℕ → ℝ)
    (A : ℕ → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < J
  fits : J ≤ n
  primes : ∀ p ∈ D, Nat.Prime p
  cop : ∀ p ∈ D, J.Coprime p
  sub : R ⊆ D
  cen : Residues.Centered R g
  budget : Residues.Budget R g A (slack J F)
  margin : 0 < ρ
  radius : ρ ≤ 1
  bounded : Bounded J F (1-ρ)

def averaged (n J : ℕ) (D R : Finset ℕ) (F : Profile) (g : ℕ → ℕ → ℝ) :=
  truncate (Residues.output J (Residues.schedule D) R g (slack J F)
    (pack n (read n J F)) (pack n (read n J (spare F))))

variable {n J : ℕ} {D R : Finset ℕ} {F : Profile} {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {ρ : ℝ}

theorem Plan.ready (h : Plan n J D R F g A ρ) : Residues.Ready J D (Residues.schedule D) :=
  Residues.ready h.primes h.cop

theorem Plan.pr (h : Plan n J D R F g A ρ) : ∀ p ∈ R, 0 < p :=
  fun p hp => (h.primes p (h.sub hp)).pos

theorem Plan.slack_pos (h : Plan n J D R F g A ρ) : 0 < slack J F :=
  h.margin.trans_le (slack_lower h.pos h.bounded)

theorem Plan.bound (h : Plan n J D R F g A ρ) : Bounded J F 1 := by
  intro r hr
  have hh := h.bounded r hr
  exact ⟨hh.meas,fun t ht => (hh.bound t ht).trans (sub_le_self _ h.margin.le)⟩

theorem Plan.averaged_bound (h : Plan n J D R F g A ρ) (j : ℕ) :
    |averaged n J D R F g j| ≤ 1 - ρ/2 :=
  Residues.radius h.ready.positive h.pr (pack_slack h.pos h.bounded h.margin.le h.radius n)
    h.budget h.slack_pos j

end
end Arithmetic.ContinuousTime
