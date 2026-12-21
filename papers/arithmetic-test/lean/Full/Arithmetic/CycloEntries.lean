import Arithmetic.GridRows
import Arithmetic.Period

/-! Exact power-basis coordinates of a monomial at a prime power.
Reduction first uses the period, then at most one geometric sum. -/
namespace Arithmetic.Grid
open Finset Polynomial
noncomputable section

variable {p d m k n a j : ℕ}

theorem reduce_period (d j i : ℕ) :
    coord (cyclotomic d ℤ) j i = coord (cyclotomic d ℤ) (j%d) i := by
  apply congrArg (fun P : ℤ[X] => P.coeff i)
  apply coeff_mod_congr (cyclotomic.monic d ℤ)
  have he : cyclotomic d ℤ ∣ (X:ℤ[X])^(d*(j/d))-1 :=
    (cyclotomic.dvd_X_pow_sub_one d ℤ).trans (diff_dvd (dvd_mul_right _ _))
  have h := dvd_mul_of_dvd_right he (X^(j%d))
  rwa [mul_sub,mul_one,← pow_add,Nat.mod_add_div] at h

theorem initial (hj : j < d.totient) (i : ℕ) :
    coord (cyclotomic d ℤ) j i = if i = j then 1 else 0 := by
  rw [coord,(modByMonic_eq_self_iff (cyclotomic.monic d ℤ)).mpr
    (degree_lt_degree (by rw [natDegree_X_pow,natDegree_cyclotomic]; exact hj)),coeff_X_pow]

theorem ordinary (j : ℕ) : coord (cyclotomic 1 ℤ) j 0 = 1 := by
  rw [reduce_period,Nat.mod_one,initial (by simp),if_pos rfl]

def tailPoly (p n a : ℕ) : ℤ[X] := -(∑ l ∈ range (p-1), X^(a + p^n*l))

theorem geometric (hp : p.Prime) (n a : ℕ) :
    X^(a + (p^(n+1)).totient) - tailPoly p n a =
      X^a * cyclotomic (p^(n+1)) ℤ := by
  rw [tailPoly,sub_neg_eq_add,cyclotomic_prime_pow_eq_geom_sum hp,
    Nat.totient_prime_pow_succ hp,mul_sum]
  have h : p = p-1+1 := by have := hp.pos; omega
  conv_rhs => arg 1; rw [h]
  rw [Finset.sum_range_succ,← pow_mul,← pow_add,add_comm]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => by rw [← pow_mul,← pow_add])

theorem tail_small (hp : p.Prime) (ha : a < p^n) :
    (tailPoly p n a).natDegree < (p^(n+1)).totient := by
  have hn := Nat.totient_pos.mpr (pow_pos hp.pos (n+1))
  rw [tailPoly,natDegree_neg,Nat.totient_prime_pow_succ hp]
  rw [Nat.totient_prime_pow_succ hp] at hn
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _
    (n := p^n * (p-1) - 1) ?_) (by omega)
  intro l hl
  rw [natDegree_X_pow]
  have h := Nat.mul_le_mul_left (p^n) (show l+1 ≤ p-1 from mem_range.mp hl)
  rw [Nat.mul_add,mul_one] at h
  omega

theorem tail_remainder (hp : p.Prime) (ha : a < p^n) :
    (X^(a + (p^(n+1)).totient)) %ₘ cyclotomic (p^(n+1)) ℤ = tailPoly p n a := by
  have he := coeff_mod_congr (cyclotomic.monic (p^(n+1)) ℤ)
    (show cyclotomic (p^(n+1)) ℤ ∣ (X^(a + (p^(n+1)).totient)) - tailPoly p n a by
      rw [geometric hp]; exact dvd_mul_left _ _)
  rw [he]
  apply (modByMonic_eq_self_iff (cyclotomic.monic _ _)).mpr
  exact degree_lt_degree (by rw [natDegree_cyclotomic]; exact tail_small hp ha)

theorem tail_coeff (hp : p.Prime) (n a i : ℕ) :
    (tailPoly p n a).coeff i = 0 ∨ (tailPoly p n a).coeff i = -1 := by
  simp only [tailPoly,coeff_neg,finset_sum_coeff,coeff_X_pow]
  by_cases h : ∃ l ∈ range (p-1), i = a + p^n*l
  · obtain ⟨l,hl,rfl⟩ := h
    right
    rw [sum_eq_single_of_mem l hl,if_pos rfl]
    intro b _ hb
    exact if_neg fun e => hb (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
      (Nat.add_left_cancel e.symm))
  · left
    push_neg at h
    rw [sum_eq_zero (fun l hl => if_neg (h l hl)),neg_zero]

theorem power_basis (hd : IsPrimePow d) (j i : ℕ) :
    |coord (cyclotomic d ℤ) j i| ≤ 1 := by
  rw [reduce_period]
  by_cases hj : j%d < d.totient
  · rw [initial hj]
    split <;> norm_num
  obtain ⟨p,n,hp,rfl⟩ := power_cases hd
  let a := j % p^(n+1) - (p^(n+1)).totient
  have he : j % p^(n+1) = a + (p^(n+1)).totient := by dsimp [a]; omega
  have hl : (p^(n+1)).totient + p^n = p^(n+1) := by
    rw [Nat.totient_prime_pow_succ hp,← Nat.mul_succ,show (p - 1).succ = p by have := hp.pos; omega,pow_succ]
  have ha : a < p^n := by have := Nat.mod_lt j (pow_pos hp.pos (n+1)); omega
  rw [coord,he,tail_remainder hp ha]
  rcases tail_coeff hp n a i with h|h <;> rw [h] <;> norm_num

variable {s : Finset ℕ}

theorem degrees (t : Row m k (k+1) s) : t.2.1.val ≤ k := by
  have h : depth m k (k+1) t.1.val ≤ k+1 := by
    rw [depth]
    split
    · exact le_rfl
    · exact Nat.succ_le_succ (mult_le _ _ _)
  exact Nat.le_of_lt_succ (t.2.1.isLt.trans_le h)

theorem entry_bound (hs : Roster m k s) (t : Row m k (k+1) s) (hj : j < n) :
    |columns t j| ≤ (n:ℤ)^k := by
  have h : |coord (cyclotomic t.1.val ℤ) j t.2.2| ≤ 1 := by
    rcases mem_insert.mp t.1.property with he|he
    · have h0 : t.2.2.val < t.1.val.totient := t.2.2.isLt
      have hh : t.1.val.totient = 1 := by rw [he,Nat.totient_one]
      have he0 := h0.trans_le hh.le
      rw [show t.2.2.val = 0 by omega,he,ordinary,abs_one]
    · exact power_basis (hs.primePow he) _ _
  rw [columns,entry,abs_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg j)]
  apply (mul_le_of_le_one_right (by positivity) h).trans
  exact (pow_le_pow_left₀ (Int.natCast_nonneg j) (by exact_mod_cast hj.le : (j:ℤ) ≤ n)
    _).trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (degrees t))

theorem ordinary_entry (t : Row m k (k+1) s) (ht : t.1.val = 1) (j : ℕ) :
    columns t j = (j:ℤ)^t.2.1.val := by
  have h0 : t.2.2.val < t.1.val.totient := t.2.2.isLt
  have hh : t.1.val.totient = 1 := by rw [ht,Nat.totient_one]
  have he0 := h0.trans_le hh.le
  rw [columns,entry,show t.2.2.val = 0 by omega]
  have h : coord (cyclotomic t.1.val ℤ) j 0 = 1 := by rw [ht,ordinary]
  rw [h,mul_one]

end
end Arithmetic.Grid
