import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Basic

namespace Interpolation
open Finset

open Polynomial

/-! Recover dyadic cyclotomic reduction from the divisor products in
characteristic two. A new divisor at the next level has that full
power of two. -/

variable {m h : ℕ}

theorem odd_pos (hm : ¬ 2 ∣ m) : 0 < m :=
  Nat.pos_of_ne_zero (fun e => hm (e.symm ▸ dvd_zero _))

theorem odd_of_factor (hm : ¬ 2 ∣ m) (hh : h ∈ m.divisors) : ¬ 2 ∣ h :=
  fun d => hm (d.trans (Nat.mem_divisors.mp hh).1)

theorem split (hm : ¬ 2 ∣ m) (i : ℕ) :
    (2^(i+1)*m).divisors =
      (2^i*m).divisors ∪ m.divisors.image (fun d => 2^(i+1) * d) := by
  have pm := odd_pos hm
  have a : 0 < 2^i*m := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  have b : 0 < 2^(i+1)*m := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  ext d
  simp only [Nat.mem_divisors,mem_union,mem_image,ne_eq,a.ne',b.ne',pm.ne',
    not_false_eq_true,and_true]
  constructor
  · intro l
    by_cases old : d ∣ 2^i*m
    · exact Or.inl old
    right
    obtain ⟨e,he⟩ := l
    have nd : ¬ 2 ∣ e := by
      rintro ⟨j,rfl⟩
      apply old
      refine ⟨j,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
      rw [pow_succ'] at he
      simpa only [mul_assoc,mul_left_comm,mul_comm] using he
    have cop : Nat.Coprime (2^(i+1)) e :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr nd).pow_left _
    have hd : 2^(i+1) ∣ d :=
      cop.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
    obtain ⟨j,rfl⟩ := hd
    exact ⟨j,⟨e,Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide) : 0 < 2^(i+1))
      (by rw [he,mul_assoc])⟩,rfl⟩
  · rintro (a|⟨e,l,rfl⟩)
    · exact a.trans (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ i)) (dvd_refl m))
    · exact Nat.mul_dvd_mul_left _ l

theorem separate (hm : ¬ 2 ∣ m) (i : ℕ) :
    Disjoint (2^i*m).divisors (m.divisors.image (fun d => 2^(i+1) * d)) := by
  rw [disjoint_left]
  intro d d1 d2
  obtain ⟨e,_,rfl⟩ := mem_image.mp d2
  have h := (dvd_mul_right _ _).trans (Nat.mem_divisors.mp d1).1
  rw [pow_succ] at h
  exact hm ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).mp h)

abbrev Binary := ZMod 2

theorem layer (hm : ¬ 2 ∣ m) (i : ℕ) :
    (∏ d ∈ m.divisors, cyclotomic (2^(i+1)*d) Binary) =
      (X^m-1 : Binary[X])^(2^i) := by
  have pm := odd_pos hm
  have a : 0 < 2^i*m := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  have b : 0 < 2^(i+1)*m := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  have eq := prod_cyclotomic_eq_X_pow_sub_one b Binary
  rw [split hm i,prod_union (separate hm i),prod_cyclotomic_eq_X_pow_sub_one a,
    prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e)] at eq
  have frob (j : ℕ) : (X^m-1 : Binary[X])^(2^j) = X^(2^j*m)-1 := by
    rw [sub_pow_char_pow _ _ j (p:=2), one_pow,← pow_mul,Nat.mul_comm m]
  have nz : (X^(2^i*m)-1 : Binary[X]) ≠ 0 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one a]
    exact prod_ne_zero_iff.mpr (fun d _ => cyclotomic_ne_zero d Binary)
  apply mul_left_cancel₀ nz
  rw [eq,← frob,← frob,← pow_add,pow_succ,Nat.mul_two]

/-- Strip the factors from proper divisors. -/
theorem power_two (hm : ¬ 2 ∣ m) (i : ℕ) :
    cyclotomic (2^i*m) Binary = cyclotomic m Binary ^ Nat.totient (2^i) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos i),
      Nat.succ_sub_one,show 2-1=1 by decide,Nat.mul_one]
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have d : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,(odd_pos hm).ne'⟩
      have prod := layer hm i
      rw [← prod_cyclotomic_eq_X_pow_sub_one (odd_pos hm),← prod_pow,
        ← prod_erase_mul _ _ d,← prod_erase_mul m.divisors (fun h => cyclotomic h Binary^(2^i)) d]
        at prod
      have pre : (∏ h ∈ m.divisors.erase m, cyclotomic (2^(i+1)*h) Binary) =
          ∏ h ∈ m.divisors.erase m, cyclotomic h Binary^(2^i) := by
        apply prod_congr rfl
        intro h hh
        obtain ⟨ne,dv⟩ := mem_erase.mp hh
        exact ih h (lt_of_le_of_ne (Nat.le_of_dvd (odd_pos hm)
          (Nat.mem_divisors.mp dv).1) ne) (odd_of_factor hm dv)
      rw [pre] at prod
      exact mul_left_cancel₀ (prod_ne_zero_iff.mpr (fun h _ =>
        pow_ne_zero _ (cyclotomic_ne_zero h Binary))) prod

end Interpolation
