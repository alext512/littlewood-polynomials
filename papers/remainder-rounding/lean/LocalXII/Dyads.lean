import LocalXII.Break

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {g u n k e d : ℕ}

theorem even_pp {d : ℕ} (h : IsPrimePow d) (he : 2 ∣ d) : ∃ i : ℕ, d = 2^(i+1) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases h
  rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow he)]
  exact ⟨i,rfl⟩

theorem dyad_iff : IsPrimePow (2*g) ↔ ∃ i : ℕ, g = 2^i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := even_pp h (dvd_mul_right _ _)
    rw [pow_succ',Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)] at hi
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    rw [← pow_succ']
    exact ⟨2,i+1,Nat.prime_two.prime,Nat.succ_pos _,rfl⟩

theorem T_pos (n : ℕ) : 0 < T n := pow_pos (by decide) _

theorem odd_quotient (hn : 0 < n) :
    ∃ t, ¬2 ∣ t ∧ n = t * T n := by
  exact ⟨n / T n, Nat.not_dvd_ordCompl Nat.prime_two hn.ne',
    (Nat.div_mul_cancel (Nat.ordProj_dvd n 2)).symm⟩

abbrev Two := ZMod 2

theorem diff_two (j i : ℕ) : ((X:Two[X])^j-1)^(2^i) = X^(j*2^i)-1 := by
  rw [pow_mul,sub_pow_char_pow,one_pow]

theorem reduce_dyad (hd : IsPrimePow (2*g)) :
    cyclotomic (2*g) Two = (X-1)^g := by
  obtain ⟨i,rfl⟩ := dyad_iff.mp hd
  rw [← pow_succ']
  have he := cyclotomic_prime_pow_mul_X_pow_sub_one Two 2 i
  have hh (j : ℕ) : (X:Two[X])^(2^j)-1 = (X-1)^(2^j) := by
    simpa only [one_mul,pow_one] using (diff_two 1 j).symm
  rw [hh,hh,pow_succ 2 i,pow_mul,sq] at he
  have nz : (X-1:Two[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:Two)
  exact mul_right_cancel₀ (pow_ne_zero (2^i) nz) he

theorem binary_limit (hn : 0 < n) :
    (X-1:Two[X])^k ∣ ones Two n ↔ k < T n := by
  obtain ⟨t,ht,eq⟩ := odd_quotient hn
  have ir : Irreducible (X-1:Two[X]) := by simpa using irreducible_X_sub_C (1:Two)
  have no : IsCoprime (X-1:Two[X]) (ones Two t) := by
    rw [ir.coprime_iff_not_dvd,← C_1,dvd_iff_isRoot,IsRoot.def]
    simpa only [ones,eval_finset_sum,eval_pow,eval_X,one_pow,sum_const,card_range,nsmul_one]
      using mt (ZMod.natCast_zmod_eq_zero_iff_dvd t 2).mp ht
  have he : (X:Two[X])^n-1 = (ones Two t)^T n * (X-1)^T n := by
    rw [← mul_pow]
    unfold ones
    rw [geom_sum_mul]
    conv_lhs => rw [eq]
    exact (diff_two t (n.factorization 2)).symm
  rw [← mul_dvd_mul_iff_right ir.ne_zero,← pow_succ,ones,geom_sum_mul,he]
  constructor
  · intro h
    have hh := no.pow.dvd_of_dvd_mul_left h
    exact (pow_dvd_pow_iff ir.ne_zero ir.not_isUnit).mp hh
  · intro h
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

end Spec

end
end LocalXII
