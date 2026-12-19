import Obstruction.Interval

namespace Obstruction
open Finset

/-! Reduce the size and parity constraints to one ordinary sign word. -/

variable {n s r i : ℕ} {u z : Word}

def readBlock (n : ℕ) (z : Word) (j : ℕ) := z (offset n + j)
def fill (n : ℕ) (u : Word) (i : ℕ) := if Inside n i then u (i - offset n) else 0
def Supported (n : ℕ) (z : Word) := ∀ i < 29, ¬Inside n i → z i = 0

theorem short_value (a : Allowed 29 n s r z) (h : Layout n s) (hi : i < 29) :
    -1 ≤ z i ∧ z i ≤ 1 := by
  have b := (a.bound i hi).trans_lt (h.ceiling i hi)
  have e : |z i| < 2 := by
    apply lt_of_not_ge
    intro ge
    have le := mul_le_mul_of_nonneg_left ge (by positivity : 0 ≤ (29:ℤ)^s)
    rw [mul_comm _ (2:ℤ)] at le
    exact not_lt_of_ge le b
  rw [abs_lt] at e
  omega

theorem support (a : Allowed 29 n s r z) (h : Layout n s) : Supported n z := by
  intro i hi out
  have hz := short_value a h hi
  have b := a.parity i hi
  have e := h.parity hi
  rw [if_neg out] at e
  omega

theorem block_signs (a : Allowed 29 n s r z) (h : Layout n s) :
    Signs 18 (readBlock n z) := by
  intro j hj
  have hi := slot n hj
  have hz := short_value a h hi
  have b := a.parity _ hi
  have e := h.parity hi
  rw [if_pos (show Inside n (offset n + j) from ⟨by omega,by omega⟩)] at e
  unfold readBlock
  omega

theorem fill_read (n : ℕ) (u : Word) (hj : i < 18) : readBlock n (fill n u) i = u i := by
  rw [readBlock, fill, if_pos (show Inside n (offset n+i) from ⟨by omega,by omega⟩),
    Nat.add_sub_cancel_left]

theorem fill_supported (n : ℕ) (u : Word) : Supported n (fill n u) :=
  fun _ _ out => if_neg out

theorem compress (h : Supported n z) (w : ℕ → ℤ) :
    ∑ i ∈ range 29, z i * w i = ∑ j ∈ range 18, readBlock n z j * w (offset n+j) := by
  let f := fun j => offset n + j
  have sub : (range 18).image f ⊆ range 29 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (slot n (mem_range.mp hj))
  rw [← sum_subset sub]
  · rw [sum_image]
    · rfl
    · intro a _ b _ eq
      exact Nat.add_left_cancel eq
  · intro i hi out
    have hn : ¬Inside n i := by
      rintro ⟨l,r⟩
      exact out (mem_image.mpr ⟨i-offset n,mem_range.mpr (by omega),Nat.add_sub_of_le l⟩)
    rw [h _ (mem_range.mp hi) hn, zero_mul]

theorem compress_sum (h : Supported n z) :
    ∑ i ∈ range 29, z i = ∑ j ∈ range 18, readBlock n z j := by
  simpa using compress h (fun _ => 1)

theorem fill_constraints (h : Layout n s) (sig : Signs 18 u) (hi : i < 29) :
    (2:ℤ) ∣ fill n u i - size 29 n i ∧
      (29:ℤ)^s * |fill n u i| ≤ size 29 n i := by
  have b := h.parity hi
  have c := h.floor i hi
  by_cases a : Inside n i
  · rw [if_pos a] at b
    rw [fill, if_pos a]
    have d := sig (i-offset n) (by unfold Inside at a; omega)
    rcases d with d|d <;> rw [d] <;> simp only [abs_neg,abs_one,mul_one] <;> omega
  · rw [if_neg a] at b
    rw [fill, if_neg a,abs_zero,mul_zero]
    omega

end Obstruction
