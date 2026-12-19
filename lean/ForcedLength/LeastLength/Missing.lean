import LeastLength.Compulsory

namespace LeastLength
open Finset

/-! The second integer comparison and its finite version. -/

variable {k m n p B : ℕ}

def missing (m p : ℕ) : Row := (p, m.factorization p + 1)

theorem missing_valid (m : ℕ) (hp : Nat.Prime p) (h : 2 < p) :
    Valid (missing m p) := ⟨hp,h,Nat.succ_pos _⟩

theorem first_missing (hm : 0 < m) (hp : Nat.Prime p) :
    ¬power (missing m p) ∣ m ∧
    ∀ a : ℕ, p ^ a ∣ m ↔ a < (missing m p).2 :=
  ⟨Nat.pow_succ_factorization_not_dvd hm.ne' hp,
    fun _ => (hp.pow_dvd_iff_le_factorization hm.ne').trans Nat.lt_succ_iff.symm⟩

def rowTest (k n B : ℕ) (r : Row) :=
  k ^ ph r * r.1 ^ k ≤ (B*n) ^ ph r

def second (k m n B : ℕ) :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → rowTest k n B (missing m p)

def checked (k m n B : ℕ) :=
  ∀ r ∈ box k, r = missing m r.1 → rowTest k n B r

def ceilingLaw (k n : ℕ) (x : ℝ) :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → price k (missing n p) ≤ x

theorem cut_second (hk : 0 < k) (h : 2*k ≤ B*n) :
    checked k m n B ↔ second k m n B := by
  constructor
  · intro test p hp hp2
    have v := missing_valid m hp hp2
    rcases le_or_gt (power (missing m p)) (cutoff k) with l|u
    · exact test _ (mem_box.mpr ⟨v,l⟩) rfl
    · exact second_automatic hk v u h
  · intro test r hr e
    have v := (mem_box.mp hr).1
    rw [e]
    exact test _ v.1 v.2.1

theorem convert_second (hk : 0 < k) (hn : 0 < n) (hb : 0 < B) :
    second k m n B ↔ ceilingLaw k m (Real.log n - Real.log k + Real.log B) := by
  constructor
  · intro h p hp hp2
    exact (second_iff hk hn hb (missing_valid m hp hp2)).mp (h p hp hp2)
  · intro h p hp hp2
    exact (second_iff hk hn hb (missing_valid m hp hp2)).mpr (h p hp hp2)

/-- The totient is monotone along powers of a fixed prime. -/
theorem tower {a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (le : a ≤ b) :
    ph (p,a) ≤ ph (p,b) := by
  change Nat.totient (p ^ a) ≤ Nat.totient (p ^ b)
  rw [Nat.totient_prime_pow hp ha, Nat.totient_prime_pow hp (ha.trans_le le)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right le _))

end LeastLength
