import Sw.Ranges

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve

theorem limit (s : Frame) (l : ℕ) (hp : Nat.Prime p) : ¬ p^(l+1) ∣ s.bulk l := by
  induction l with
  | zero =>
    simp only [Frame.bulk,range_zero,prod_empty,zero_add,pow_one,Nat.dvd_one]
    exact hp.ne_one
  | succ l ih =>
    intro d
    unfold Frame.bulk at d
    rw [prod_range_succ,mul_comm] at d
    exact ih (peel_prime hp d)

theorem bound (s : Frame) (l : ℕ) (hp : Nat.Prime p) (dv : p^(j+1) ∣ s.bulk l) :
    p ≤ s.cut j := by
  induction l with
  | zero => exact (limit s 0 hp ((pow_dvd_pow p (by omega : 0+1 ≤ j+1)).trans dv)).elim
  | succ l ih =>
    by_contra! h
    have le : j ≤ l := by
      by_contra! a
      exact limit s (l+1) hp ((pow_dvd_pow p (by omega : l+1+1 ≤ j+1)).trans dv)
    have c := coprime_cut hp (Or.inr ((s.antitone le).trans_lt h))
    unfold Frame.bulk at dv
    rw [prod_range_succ] at dv
    exact not_le_of_gt h (ih ((c.pow_left _).dvd_of_dvd_mul_right dv))

theorem exact_at (s : Frame) (big : s.cut l ≤ 1) (t : ℕ) (hp : Nat.Prime p) (odd : 2 < p) :
    p^(j+1) ∣ 2^t*s.bulk l ↔ p ≤ s.cut j := by
  have c := ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right t
  refine ⟨fun d => bound s l hp ((c.pow_left _).dvd_of_dvd_mul_left d),fun h => ?_⟩
  apply dvd_mul_of_dvd_right
  apply s.bulk_dvd hp odd _ h
  by_contra! g
  have := h.trans ((s.antitone g).trans big)
  omega

theorem two_at (s : Frame) (l t : ℕ) :
    2^j ∣ 2^t*s.bulk l ↔ j ≤ t := by
  have c : Nat.Coprime 2 (s.bulk l) := by
    induction l with
    | zero => simp [Frame.bulk]
    | succ l ih =>
      rw [Frame.bulk,prod_range_succ]
      exact ih.mul_right (coprime_cut Nat.prime_two (Or.inl rfl))
  exact ⟨fun h => (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((c.pow_left _).dvd_of_dvd_mul_right h),
    fun h => dvd_mul_of_dvd_left (pow_dvd_pow _ h) _⟩

theorem move (d : ℕ) (g : a = b) : d ∣ a ↔ d ∣ b := g ▸ Iff.rfl

theorem bulk_eq (s : Frame) (l t : ℕ) :
    (2^t * ∏ i ∈ range l, J (s.cut i)) = 2^t * s.bulk l := rfl

theorem small_cut (hp : Nat.Prime p) (odd : 2 < p) :
    p^(j+1) ∣ small ↔ p ≤ cut3 j := by
  rw [small,small_repr J, bulk_eq]
  exact exact_at frame3 (by decide : frame3.cut 7 ≤ 1) 28 hp odd

theorem large_cut (hp : Nat.Prime p) (odd : 2 < p) :
    p^(j+1) ∣ large ↔ p ≤ cut31 j := by
  rw [large,large_repr J, bulk_eq]
  exact exact_at frame31 (by decide : frame31.cut 11 ≤ 1) 40 hp odd

theorem small_two : 2^j ∣ small ↔ j ≤ 28 := by
  rw [small,small_repr J, bulk_eq]
  exact two_at frame3 7 28

theorem large_two : 2^j ∣ large ↔ j ≤ 40 := by
  rw [large,large_repr J, bulk_eq]
  exact two_at frame31 11 40

end LogTest

end
end Shortest.Frequency
