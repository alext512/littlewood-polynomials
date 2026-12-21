import Sw.Even

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {n y t r : ℕ} {s : Frame}

theorem layer_line (y : ℕ) : (X-1)*layer y 1 = X^y-1 := by
  simpa using layer_identity y 1

theorem layer_split (n y t : ℕ) (e : n = y*2^t) :
    reduce 2 (layer n 1) =
      (X-1)^(2^t-1) * (reduce 2 (layer y 1))^(2^t) := by
  have ne : (X-1 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have H := congrArg (Polynomial.eval (0:ZMod 2)) h
    simp at H
  have g : (X-1 : (ZMod 2)[X]) * reduce 2 (layer n 1) = X^n-1 := by
    have h := congrArg (reduce 2) (layer_line n)
    simpa [reduce] using h
  have q : (X-1 : (ZMod 2)[X]) * reduce 2 (layer y 1) = X^y-1 := by
    have h := congrArg (reduce 2) (layer_line y)
    simpa [reduce] using h
  apply mul_left_cancel₀ ne
  rw [g,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by positivity : 0 < 2^t),
      ← mul_pow,q,sub_pow_char_pow,one_pow,e,pow_mul]

theorem Frame.parity (s : Frame) (e : n = y*2^t) (py : 0 < y)
    (room : 2*s.U ≤ 2^t) (space : r+s.x*(2*s.U) < 2^t)
    (fit : ∀ v ∈ s.odds, idx v ∣ y) :
    reduce 2 (s.beginning r) ∣ reduce 2 (layer n 1) := by
  rw [layer_split n y t e,Frame.beginning,s.split_mult,map_mul,map_mul,s.even_prod,
    map_pow,show reduce 2 (X-1) = X-1 by simp [reduce],←mul_assoc,←pow_add]
  have z := map_dvd (reduce 2) (Frame.odd_dvd fit py room)
  rw [map_pow] at z
  exact mul_dvd_mul (pow_dvd_pow _ (by have := s.tax_le; omega)) z

theorem representative (p : ℕ) (f : (ZMod p)[X]) [NeZero p] :
    ∃ F : ℤ[X], reduce p F = f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨A,rfl⟩ := ha
    obtain ⟨B,rfl⟩ := hb
    exact ⟨_,map_add (reduce p) A B⟩
  | monomial n a =>
    exact ⟨monomial n a.val,by simp [reduce]⟩

end
end Shortest.Frequency
