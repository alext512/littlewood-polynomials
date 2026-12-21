import Sw.Cross

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

/-- The factor left by the t-th cyclotomic polynomial at one. -/
def toll (t : ℕ) := ((phi t).eval 1).toNat

variable {c e d p k : ℕ}

theorem toll_prime (hp : Nat.Prime p) (j : ℕ) : toll (p^(j+1)) = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  simp [toll,phi,eval_one_cyclotomic_prime_pow]

theorem toll_cases (hc : 1 < c) : toll c = 1 ∨
    ∃ p j : ℕ, Nat.Prime p ∧ c = p^(j+1) ∧ toll c = p := by
  by_cases e : ∃ p j : ℕ, Nat.Prime p ∧ c = p^(j+1)
  · obtain ⟨p,j,h,rfl⟩ := e
    exact .inr ⟨p,j,h,rfl,toll_prime h _⟩
  · have f {p : ℕ} (h : Nat.Prime p) (i : ℕ) : p^i ≠ c := by
      cases i with
      | zero => simp [ne_of_lt hc]
      | succ i => exact fun g => e ⟨p,i,h,g.symm⟩
    exact .inl (by simp [toll,phi,eval_one_cyclotomic_not_prime_pow f])

theorem toll_eq (hc : 1 < c) : (phi c).eval 1 = toll c := by
  by_cases e : ∃ p j : ℕ, Nat.Prime p ∧ c = p^(j+1)
  · obtain ⟨p,j,h,rfl⟩ := e
    haveI : Fact p.Prime := ⟨h⟩
    rw [phi,eval_one_cyclotomic_prime_pow,toll_prime h]
  · have f {p : ℕ} (h : Nat.Prime p) (i : ℕ) : p^i ≠ c := by
      cases i with
      | zero => simp [ne_of_lt hc]
      | succ i => exact fun g => e ⟨p,i,h,g.symm⟩
    simp [toll,phi,eval_one_cyclotomic_not_prime_pow f]

theorem toll_pos (h : 1 < c) : 0 < toll c := by
  rcases toll_cases h with l|⟨p,j,hp,_,r⟩
  · rw [l]; decide
  · rw [r]; exact hp.pos

theorem toll_at (h : 1 < c) : (cyclotomic c ℂ).eval 1 = toll c := by
  have eq := congrArg (Int.castRingHom ℂ) (toll_eq h)
  rw [← eval_one_map] at eq
  simpa [phi] using eq

theorem large_divisor (h : e ∈ d.divisors.erase 1) : 1 < e :=
  lt_of_le_of_ne (Nat.pos_of_mem_divisors (mem_erase.mp h).2) (mem_erase.mp h).1.symm

theorem toll_prod (hd : 0 < d) : ∏ c ∈ d.divisors.erase 1, toll c = d := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_prod]
  calc
    _ = ∏ i ∈ d.divisors.erase 1, (phi i).eval 1 :=
      prod_congr rfl fun _ h => (toll_eq (large_divisor h)).symm
    _ = d := by
      unfold phi
      rw [← eval_prod,prod_cyclotomic_eq_geom_sum hd,eval_finset_sum]
      simp

def up (k m : ℕ) := (k+m-1)/m

theorem up_le {m : ℕ} (hm : 0 < m) : up k m ≤ c ↔ k ≤ m*c := by
  rw [up,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul,Nat.mul_comm c]
  omega

def price (d e k : ℕ) :=
  if e ∣ d then toll (d/e) ^ (up k (d/e).totient)
  else if d ∣ e then toll (e/d) ^ k else 1

theorem choice (hd : 0 < d) (he : 0 < e) (hne : e ≠ d) (k : ℕ) :
    Pays d (phi e ^ k) (price d e k) ∧ 0 < price d e k := by
  have more {a b : ℕ} (u : a ∣ b) (_ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) : 1 < b/a := by
    have := Nat.mul_div_cancel' u
    by_contra! h
    have hl := Nat.mul_le_mul_left a h
    rw [this,mul_one] at hl
    exact hn (le_antisymm (Nat.le_of_dvd hb u) hl)
  unfold price
  split
  next h =>
    have l := more h he hd hne
    refine ⟨?_,pow_pos (toll_pos l) _⟩
    have b := packet_price hd (Nat.mul_div_cancel' h).symm (toll_at l)
    refine (b.pow _).weaken ?_
    rw [←pow_mul]
    exact pow_dvd_pow _ ((up_le (Nat.totient_pos.mpr (by omega : 0 < d/e))).mp le_rfl)
  next _ =>
    split
    next h =>
      have l := more h hd he hne.symm
      exact ⟨(upper_price hd he (Nat.mul_div_cancel' h).symm (toll_at l)).pow k,
        pow_pos (toll_pos l) _⟩
    next g =>
      exact ⟨by simpa using (incomparable he hd (by assumption) g).pow k,one_pos⟩

end
end Shortest.Frequency
