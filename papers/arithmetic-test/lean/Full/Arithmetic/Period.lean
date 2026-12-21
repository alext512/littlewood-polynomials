import Arithmetic.Roster
import Arithmetic.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.CharP.Lemmas

/-! Binary periods. A factor at odd order costs only one copy of
X^J-1 per copy of the factor. A binary factor costs its totient.
Bounding both by their degrees enables the exact period from (34). -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

abbrev F₂ := ZMod 2
def oddPeriod (s : Finset ℕ) := (s.filter fun d => ¬2 ∣ d).lcm id
def binaryPower (m k : ℕ) (s : Finset ℕ) := Nat.log 2 (pad m k s).natDegree + 1
def period (m k : ℕ) (s : Finset ℕ) := oddPeriod s * 2 ^ binaryPower m k s

variable {m k b d J n p : ℕ} {s : Finset ℕ}

theorem oddPeriod_pos (s : Finset ℕ) : 0 < oddPeriod s := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,oddPeriod,Finset.lcm_eq_zero_iff]
  rintro ⟨d,hd,he⟩
  have hh := (mem_filter.mp hd).2
  exact hh (by rw [show d = 0 from he]; exact dvd_zero _)

theorem oddPeriod_dvd (hd : d ∈ s) (ho : ¬2 ∣ d) : d ∣ oddPeriod s :=
  Finset.dvd_lcm (f := id) (mem_filter.mpr ⟨hd,ho⟩)

theorem period_pos (m k : ℕ) (s : Finset ℕ) : 0 < period m k s :=
  mul_pos (oddPeriod_pos _) (pow_pos (by decide) _)

theorem binaryPower_gt (m k : ℕ) (s : Finset ℕ) :
    (pad m k s).natDegree < 2 ^ binaryPower m k s :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem diff_dvd {R : Type} [CommRing R] (h : d ∣ n) :
    (X^d-1 : R[X]) ∣ X^n-1 := by
  obtain ⟨j,rfl⟩ := h
  exact pow_one_sub_dvd_pow_mul_sub_one X d j

theorem binary_diff (J i : ℕ) :
    ((X:F₂[X])^J-1)^(2^i) = X^(J*2^i)-1 := by
  rw [pow_mul,sub_pow_char_pow,one_pow]

theorem binary_prime (i : ℕ) :
    cyclotomic (2^(i+1)) F₂ = (X-1)^(2^i) := by
  have he := cyclotomic_prime_pow_mul_X_pow_sub_one F₂ 2 i
  have hh (j : ℕ) : (X:F₂[X])^(2^j)-1 = (X-1)^(2^j) := by
    simpa only [one_mul,pow_one] using (binary_diff 1 j).symm
  rw [hh,hh,pow_succ 2 i,pow_mul,sq] at he
  have hn : (X-1:F₂[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:F₂)
  exact mul_right_cancel₀ (pow_ne_zero (2^i) hn) he

theorem even_power (hd : IsPrimePow d) (he : 2 ∣ d) : ∃ i : ℕ, d = 2^(i+1) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow he)]
  exact ⟨i,rfl⟩

theorem Roster.binary_factor (hs : Roster m k s) (hd : d ∈ insert 1 s) :
    cyclotomic d F₂ ∣ (X^(oddPeriod s)-1)^d.totient := by
  by_cases he : 2 ∣ d
  · have hh : d ∈ s := (mem_insert.mp hd).resolve_left (by rintro rfl; norm_num at he)
    obtain ⟨i,rfl⟩ := even_power (hs.primePow hh) he
    rw [binary_prime,Nat.totient_prime_pow_succ Nat.prime_two,show 2-1=1 by decide,mul_one]
    apply pow_dvd_pow_of_dvd
    simpa only [pow_one] using (diff_dvd (R := F₂) (one_dvd (oddPeriod s)))
  · have hu : d ∣ oddPeriod s := (mem_insert.mp hd).elim (fun h => h ▸ one_dvd _)
      (fun hi => oddPeriod_dvd hi he)
    exact ((cyclotomic.dvd_X_pow_sub_one d F₂).trans (diff_dvd hu)).trans
      (dvd_pow_self _ (Nat.totient_pos.mpr (hs.index hd)).ne')

theorem Roster.binary_bound (hs : Roster m k s) :
    (pad m k s).map modTwo ∣ (X^(oddPeriod s)-1)^(pad m k s).natDegree := by
  rw [hs.factors,Polynomial.map_prod,natDegree_prod_of_monic _ _
    (fun d _ => (cyclotomic.monic d ℤ).pow _),← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro d hd
  rw [natDegree_pow,natDegree_cyclotomic,Polynomial.map_pow,map_cyclotomic,
    mul_comm (nodeCap _ _ _ + 1),pow_mul]
  exact pow_dvd_pow_of_dvd (hs.binary_factor hd) _

theorem Roster.binary_period (hs : Roster m k s) (hb : period m k s ∣ b) :
    (pad m k s).map modTwo ∣ ones F₂ b := by
  have hx : (X-1:F₂[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:F₂)
  apply (mul_dvd_mul_iff_right hx).mp
  rw [ones,geom_sum_mul]
  have he : (X-1:F₂[X]) ∣ X^(oddPeriod s)-1 := by
    simpa only [pow_one] using (diff_dvd (R := F₂) (one_dvd (oddPeriod s)))
  refine (mul_dvd_mul hs.binary_bound he).trans ?_
  rw [← pow_succ]
  refine (pow_dvd_pow _ (binaryPower_gt m k s)).trans ?_
  rw [binary_diff]
  exact diff_dvd hb

theorem Roster.period_multiple (hs : Roster m k s) (hd : d ∈ s) :
    d ∣ period m k s := by
  by_cases he : 2 ∣ d
  · have hh : cyclotomic d ℤ ∣ pad m k s :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem _ hd) _
    have hl := (natDegree_le_of_dvd hh (pad_monic hs.room hs.bound s).ne_zero).trans_lt
      (binaryPower_gt m k s)
    obtain ⟨i,rfl⟩ := even_power (hs.primePow hd) he
    rw [natDegree_cyclotomic,Nat.totient_prime_pow_succ Nat.prime_two,
      show 2-1=1 by decide,mul_one] at hl
    have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hu) _
  · exact dvd_mul_of_dvd_left (oddPeriod_dvd hd he) _

theorem Roster.lcm_period (hs : Roster m k s) : s.lcm id ∣ period m k s :=
  Finset.lcm_dvd fun _ hd => hs.period_multiple hd

theorem Roster.degree_pos (hs : Roster m k s) : 0 < (pad m k s).natDegree := by
  have hh : X-1 ∣ pad m k s := by
    rw [hs.factorization]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hs.pos.ne') _
  have hx : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  exact (show 0 < (X-1:ℤ[X]).natDegree by omega).trans_le
    (natDegree_le_of_dvd hh (pad_monic hs.room hs.bound s).ne_zero)

theorem Roster.period_cofactor (hs : Roster m k s) : 2^binaryPower m k s ≤ m^15 := by
  have he := (Nat.pow_log_le_self 2 hs.degree_pos.ne').trans
    (Nat.le_of_succ_le (pad_degree hs.room hs.bound hs.sub))
  have := hs.room.1
  rw [binaryPower,pow_succ,show m^15 = m^14*m by ring]
  exact Nat.mul_le_mul he (by omega)

end
end Arithmetic
