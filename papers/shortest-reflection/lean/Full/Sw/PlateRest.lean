import Sw.PlatePrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 600000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

open Little
variable {fee : ℕ}

theorem late_entry (s : Frame) (es : s = frame3) {v : Tag} {F : ℤ[X]} (p : v ∈ s.flex)
    (z : (∃ i < 6, v = tag s.P i) ∨ (v.1 ≠ s.P ∧ v.1 ≠ 2 ∧ s.cut v.2 < v.1))
    (h : Wide s v H G F) :
    Nonempty (Term s v (H+1) small denom (account v) G) := by
  by_cases a : v = tag 3 5
  · have g := sixth_numbers v a
    apply sixth_panel p h (by rw [es];exact g) (by rw [es])
    rw [a]
    decide +kernel
  rw [account_regular a]
  rcases z with ⟨i,hi,rfl⟩|⟨e,b,c⟩
  · have eq : s.P = 3 := by rw [es]; rfl
    apply first_five p h eq _ _ _ (by rw [es])
    · rw [es]; exact (six hi).2.2.more (tariff_three _)
    · rw [es]; exact (six hi).1
    rw [es]; exact (six hi).2.1
  have g := s.flex_member v p
  have f : 2*s.padding (H+1) ≤ small := by rw [es]; exact le_trans (by decide +kernel) size
  have cost : 2*denom*idx v*4*v.1^s.bill H v ≤ small*tariff v := by
    rw [es] at e c g ⊢
    exact outer_charge3 g.1 g.2.1 b c e
  have base := Frame.external_start p e
  refine late_wide p h (W:=small-s.padding (H+1)) (k:=1)
    (by have := positive;omega) one_pos ?_ ?_
  · rw [base,zero_mul,zero_add]; omega
  rw [base,pow_zero,pow_zero,mul_one,mul_one]
  have z := Nat.mul_le_mul_right (tariff v) (show small ≤ 2*(small-s.padding (H+1)) by omega)
  rw [mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact le_trans (by ring_nf; exact le_rfl) (cost.trans z)

theorem late_rest (s : Frame) (es : s=frame3)
    (wide : ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v H G Y) :
    ∀ v ∈ s.fresh.erase (tag s.P 6), Nonempty (Term s v (H+1) small denom (account v) G) := by
  intro v hv
  obtain ⟨Y,y⟩ := wide v hv
  exact late_entry s es (left_cases hv (by rw [es];rfl)).1
    (left_cases hv (by rw [es];rfl)).2 y

end Refinement

end
end Shortest.Frequency
