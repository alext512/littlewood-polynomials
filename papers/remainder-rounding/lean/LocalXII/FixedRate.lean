import LocalXII.PricesE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

def missing (a p : ℕ) := p^(a.factorization p+1)

def progressionRates (a b : ℕ) : Set ℝ :=
  {z | ∃ p : ℕ, Nat.Prime p ∧ 2 < p ∧ ¬p ∣ b ∧
    z = Real.log p / (missing a p).totient}

def rho (a b : ℕ) := sSup (progressionRates a b)

theorem missing_pp (a : ℕ) (hp : Nat.Prime p) : IsPrimePow (missing a p) :=
  hp.isPrimePow.pow (Nat.succ_ne_zero _)

theorem missing_score (a : ℕ) (hp : Nat.Prime p) :
    score 1 (missing a p) = Real.log p / (missing a p).totient := by
  have h : (missing a p).minFac = p := hp.pow_minFac (Nat.succ_ne_zero _)
  rw [score,h]
  norm_num

theorem fixed_max (a : ℕ) (hb : 0 < b) : IsGreatest (progressionRates a b) (rho a b) := by
  classical
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (b+3)
  have miss : ¬p ∣ b := fun h => by have := Nat.le_of_dvd hb h; omega
  let c := score 1 (missing a p)
  have live : c ∈ progressionRates a b := ⟨p,prime,by omega,miss,missing_score a prime⟩
  have pos : 0 < c := score_pos (by decide) (missing_pp a prime)
  let f := insert c (((powers 1 c).image (score 1)).filter (· ∈ progressionRates a b))
  have ne : f.Nonempty := insert_nonempty _ _
  have mem : f.max' ne ∈ progressionRates a b := by
    rcases mem_insert.mp (max'_mem f ne) with h|h
    · exact h.symm ▸ live
    · exact (mem_filter.mp h).2
  have high : f.max' ne ∈ upperBounds (progressionRates a b) := by
    rintro z ⟨q,hq,od,no,rfl⟩
    rw [← missing_score a hq]
    rcases le_total (score 1 (missing a q)) c with l|l
    · exact l.trans (le_max' f _ (mem_insert_self _ _))
    apply le_max'
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr
      ⟨missing a q,(mem_powers pos).mpr ⟨missing_pp a hq,l⟩,rfl⟩,
      ⟨q,hq,od,no,missing_score a hq⟩⟩)
  have g : IsGreatest (progressionRates a b) (f.max' ne) := ⟨mem,high⟩
  unfold rho
  rw [g.csSup_eq]
  exact g

theorem rho_bounds (a : ℕ) (hb : 0 < b) : 0 < rho a b ∧ rho a b ≤ Real.log 2 := by
  obtain ⟨p,hp,_,_,e⟩ := (fixed_max a hb).1
  rw [e,← missing_score a hp]
  exact ⟨score_pos (by decide) (missing_pp a hp),by simpa using score_bound (missing_pp a hp) 1⟩

theorem fixed_missing (ha : 0 < a) (hp : Nat.Prime p) (h : ¬p ∣ b) (j : ℕ) :
    ¬missing a p ∣ a*b^j := by
  have pos : 0 < b := Nat.pos_of_ne_zero (fun e => h (e.symm ▸ dvd_zero _))
  rw [missing,hp.pow_dvd_iff_le_factorization (by positivity),Nat.factorization_mul
    ha.ne' (by positivity),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (fun dv => h (hp.dvd_of_dvd_pow dv))]
  omega

theorem fixed_lower (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (j : ℕ) :
    (k:ℝ)*rho a b ≤ logB (a*b^j) k := by
  obtain ⟨p,hp,od,h,e⟩ := (fixed_max a hb).1
  have odd : ¬2 ∣ missing a p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow d)
    omega
  rw [e,← missing_score a hp,score,Nat.cast_one,one_mul,← mul_div_assoc]
  exact missB hk (missing_pp a hp) odd (fixed_missing ha hp h j)

end Spec

end
end LocalXII
