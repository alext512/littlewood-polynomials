import SignReserve.Average

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Labels are one less than the actual positive stride. -/
def steps (d r m : ℕ) := Ico r ((m-2*r)/d)

variable {d r m a j t : ℕ} {L : ℤ[X]}

theorem steps_big (hd : 0 < d) (rd : r ≤ d) (room : 10*d^2 ≤ m) :
    m ≤ 2*d*(steps d r m).card := by
  rw [steps,Nat.card_Ico]
  have dp : d ≤ d^2 := by nlinarith
  have hd' := Nat.mul_le_mul_left d rd
  have div : m-2*r < (m-2*r)/d*d + d := by
    have := Nat.mod_add_div (m-2*r) d
    have := Nat.mod_lt (m-2*r) hd
    rw [mul_comm _ d]
    omega
  have h := Nat.mul_le_mul_left d (show (m-2*r)/d ≤ (m-2*r)/d-r+r by omega)
  rw [mul_add,mul_comm d ((m-2*r)/d)] at h
  have hb : m ≤ m-2*r+2*r := by omega
  nlinarith

theorem step_range (hd : 0 < d) (ht : t ∈ steps d r m) :
    r < t+1 ∧ d*(t+1) + 2*r ≤ m := by
  obtain ⟨le,lt⟩ := mem_Ico.mp ht
  have mul := (Nat.mul_le_mul_left d lt).trans (Nat.mul_div_le (m-2*r) d)
  change d*(t+1) ≤ m-2*r at mul
  have := Nat.mul_pos hd (by omega : 0 < t+1)
  exact ⟨by omega,by omega⟩

/-- An auxiliary length orients the available relation. Actual copies stay
inside the requested block on the original sequence. -/
theorem stride_room (hd : 0 < d) (pos : 0 < r)
    (side : (a ≤ j+r ∧ j < a+r) ∨ (a+m ≤ j+r ∧ j < a+m+r)) :
    ∃ b, ∀ t ∈ steps d r m, t < count d b ∧
      ∀ x ∈ sites L d b j t, a ≤ x ∧ x < a+m := by
  have mul : ∀ i t : ℕ, 1 ≤ i → i ≤ d → t+1 ≤ i*(t+1) ∧ i*(t+1) ≤ d*(t+1) :=
    fun i t p h => ⟨Nat.le_mul_of_pos_left _ p,Nat.mul_le_mul_right _ h⟩
  rcases side with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · let b := 2*(j+m)+1
    have ed : edge d b j = 0 := if_pos (by unfold b; omega)
    refine ⟨b,fun t ht => ?_⟩
    obtain ⟨low,high⟩ := step_range hd ht
    have lt : t < count d b := by
      change t+1 ≤ (b-1)/(2*d)
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm,mul_assoc]
      unfold b
      omega
    refine ⟨lt,fun x hx => ?_⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨ne,inR⟩ := mem_erase.mp (mem_filter.mp hi').1
    rw [ed] at ne
    obtain ⟨lb,ub⟩ := mul i t (by omega) (Nat.le_of_lt_succ (mem_range.mp inR))
    rw [hit,base,ed,zero_mul,Nat.sub_zero]
    omega
  · let b := 2*j
    have ed : edge d b j = d := if_neg (by unfold b; omega)
    refine ⟨b,fun t ht => ?_⟩
    obtain ⟨low,high⟩ := step_range hd ht
    have lt : t < count d b := by
      change t+1 ≤ (b-1)/(2*d)
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm,mul_assoc]
      unfold b
      omega
    refine ⟨lt,fun x hx => ?_⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨ne,inR⟩ := mem_erase.mp (mem_filter.mp hi').1
    rw [ed] at ne
    have max := mem_range.mp inR
    have ub := Nat.mul_le_mul_right (t+1) (show i+1 ≤ d by omega)
    rw [add_mul,one_mul] at ub
    rw [hit,base,ed]
    omega

end
end LocalXII
