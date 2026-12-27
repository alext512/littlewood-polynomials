import LocalXII.ImageUniform
import LocalXII.TwoMoments

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

/-- Two bits per slot. The high bit selects +1, otherwise the low bit
selects −1 or 0. No condition is placed on unused slots. -/
abbrev Tape (w : ℕ) := Fin w → Bool × Bool

def digit (t : Tape w) (i : ℕ) : ℤ :=
  if h : i < w then
    if (t ⟨i,h⟩).1 then 1 else if (t ⟨i,h⟩).2 then -1 else 0
  else 0

def decode (t : Tape w) := pack w (digit t)

def encode (w : ℕ) (L : ℤ[X]) : Tape w :=
  fun i => (decide (L.coeff i = 1), decide (L.coeff i = -1))

theorem bits (w : ℕ) : Fintype.card (Tape w) = 2^(2*w) := by
  simp [Tape,Fintype.card_fun,pow_mul]

theorem alphabet (t : Tape w) (j : ℕ) :
    digit t j = 0 ∨ digit t j = 1 ∨ digit t j = -1 := by
  unfold digit
  split_ifs <;> simp

theorem decoded (t : Tape w) (j : ℕ) : (decode t).coeff j = digit t j := by
  by_cases hj : j < w
  · exact pack_coeff _ hj
  · rw [digit,dif_neg hj,decode,pack,finset_sum_coeff]
    apply sum_eq_zero
    intro i hi
    have ne : i ≠ j := by have := mem_range.mp hi; omega
    simp [coeff_C_mul,coeff_X_pow,ne,Ne.symm ne]

theorem recover (p : Relation L k) (sz : L.natDegree+1 ≤ w) :
    decode (encode w L) = L := by
  ext i
  rw [decoded]
  by_cases hi : i < w
  · rcases p.small i with e|e|e <;> simp [digit,hi,encode,e]
  · rw [digit,dif_neg hi,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem decoded_length (t : Tape w) (ne : decode t ≠ 0) : (decode t).natDegree+1 ≤ w := by
  by_cases h : w = 0
  · subst w; simp [decode,pack] at ne
  exact pack_width (Nat.pos_of_ne_zero h) _

end Advice

end
end LocalXII
