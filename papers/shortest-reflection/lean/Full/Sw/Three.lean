import Sw.Parameters
import Reflection.Bounds

namespace Shortest
open Reflection

variable {N a s ρ : ℕ} {f z : Word}

theorem Profile.site (p m : ℕ) (H : Profile p m a s ρ (poly N f) z) (i : ℕ) :
    Reflection.weight N (p*m) f i = (p:ℤ)^a*z i := by
  rw [← slot_weight]
  exact H.read _

theorem three_rows {m : ℕ} (H : Profile 3 m a s ρ (poly N f) z) :
    RowLaws m (3^a) (Reflection.weight N (3*m) f) := by
  constructor
  · intro i _
    rw [Profile.site _ _ H,Nat.cast_pow]
    exact dvd_mul_right _ _
  · intro i hi
    have e := H.balance i hi
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_zero,
      mul_one,mul_two] at e
    rw [Profile.site _ _ H,Profile.site _ _ H,Profile.site _ _ H,
      ← mul_add,← mul_add,Nat.add_comm i m,Nat.add_comm i (2*m),two_mul,e,mul_zero]

theorem three_diff {m : ℕ} (H : Profile 3 m a 2 ρ (poly N f) z) :
    Differences m (3^a) (Reflection.weight N (3*m) f) := by
  intro i hi
  have e := H.balance i hi
  have e' := H.low i hi 1 (by decide)
  simp only [digit,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_zero,
    mul_one,mul_two,Nat.choose_one_right,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    zero_mul,one_mul] at e e'
  change (3:ℤ) ∣ z (m+i) + 2*z (m+m+i) at e'
  obtain ⟨w,hw⟩ := e'
  have aux (j : ℕ) (h : (3:ℤ) ∣ z j - z (m+m+i)) :
      (3:ℤ)*((3^a:ℕ):ℤ) ∣ Reflection.weight N (3*m) f j -
        Reflection.weight N (3*m) f (i+2*m) := by
    rw [Profile.site _ _ H,Profile.site _ _ H,← mul_sub,Nat.add_comm i (2*m),two_mul,
      mul_comm (3:ℤ) _,Nat.cast_pow]
    exact mul_dvd_mul (dvd_refl _) h
  constructor
  · exact aux i ⟨-w,by omega⟩
  · apply aux
    rw [Nat.add_comm i m]
    exact ⟨w-z (m+m+i),by omega⟩

theorem three_laws (le : N ≤ 3^38602) :
    LowLaw N 2187 (3^38593) 168779537 ∧ HighLaw N 2187 (3^38593) 168781723 := by
  constructor
  · intro g sg og
    obtain ⟨z,H⟩ := three_low le sg og
    exact three_rows H
  · intro g sg og
    obtain ⟨z,H⟩ := three_high le sg og
    exact three_diff H

theorem from_layout (h : Layout N 2187 (3^38593)) : N ≤ 3^38602 := by
  rw [show 38602 = 9+38593 by decide,pow_add]
  exact h.upper.le.trans (Nat.mul_le_mul_right _ (by decide))

theorem at_three (h : Layout N 2187 (3^38593)) (hs : Signs N f)
    (ho : Vanishes N 168779537 f) :
    Triples 2187 (3^38593) (Reflection.weight N (3*2187) f) ∧ ¬Palindrome N f ∧
      ¬Vanishes N 168781724 f := by
  obtain ⟨lo,hi⟩ := three_laws (from_layout h)
  obtain ⟨t,a,b⟩ := obstruction h hs (lo _ hs ho)
  exact ⟨t,a,fun e => b (hi _ hs e)⟩

end Shortest
