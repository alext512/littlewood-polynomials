import Sw.Internal
import Sw.Segment

namespace Shortest
open Sieve Finset
variable {p n i q a : ℕ}

theorem jzero : J 0 = 1 := by simp [J,segment,atPrime]

theorem jsucc (q : ℕ) : J (q+1) = J q * atPrime (q+1) := by
  simp only [J,segment,prod_range_succ,zero_add]

theorem coprime_cut (hp : Nat.Prime p) (e : p=2 ∨ q < p) : Nat.Coprime p (J q) := by
  induction q with
  | zero => simp [jzero]
  | succ q ih =>
    rw [jsucc]
    unfold atPrime
    split
    next h =>
      have c := (Nat.coprime_primes hp h.2).mpr (by omega)
      exact (ih (by omega)).mul_right c
    next => rw [mul_one]; exact ih (by omega)

theorem one_cut (h : Paid n 0 q) : J q ∣ n := by
  induction q with
  | zero => simp [jzero]
  | succ q ih =>
    have prev := ih (fun p a b c => h p a b (by omega))
    rw [jsucc]
    unfold atPrime
    split
    next a =>
      exact (coprime_cut a.2 (.inr (Nat.lt_succ_self _))).symm.mul_dvd_of_dvd_of_dvd
        prev (by simpa using h _ a.1 a.2 le_rfl)
    next => rwa [mul_one]

theorem peel_prime (hp : Nat.Prime p) (h : p^(i+1) ∣ J q * n) : p^i ∣ n := by
  induction q with
  | zero =>
    rw [jzero,one_mul] at h
    exact (pow_dvd_pow p (Nat.le_succ i)).trans h
  | succ q ih =>
    rw [jsucc] at h
    unfold atPrime at h
    split at h
    next e =>
      by_cases eq : p=q+1
      · rw [←eq,Nat.mul_right_comm,pow_succ] at h
        have d : p^i ∣ J q * n := (Nat.mul_dvd_mul_iff_right hp.pos).mp h
        exact ((coprime_cut hp (Or.inr (by omega))).pow_left i).dvd_of_dvd_mul_left d
      · have c := ((Nat.coprime_primes hp e.2).mpr eq).pow_left (i+1)
        rw [Nat.mul_right_comm] at h
        exact ih (c.dvd_of_dvd_mul_right h)
    next => rw [mul_one] at h; exact ih h

def Need (n i : ℕ) : List ℕ → Prop
  | [] => True
  | q :: l => Paid n i q ∧ Need n (i+1) l

theorem Need.peel {l : List ℕ} (h : Need (J q * n) (i+1) l) : Need n i l := by
  induction l generalizing i with
  | nil => trivial
  | cons a t ih =>
    rw [Need] at h ⊢
    exact ⟨fun p p2 hp pa => peel_prime hp (h.1 p p2 hp pa),ih h.2⟩

theorem assemble {l : List ℕ} (h : Need n 0 l) (d : 2^a ∣ n) :
    2^a * (l.map J).prod ∣ n := by
  induction l generalizing n with
  | nil => simpa
  | cons q l ih =>
    rw [Need] at h
    obtain ⟨r,rfl⟩ := one_cut h.1
    have e := ((coprime_cut (q:=q) Nat.prime_two (.inl rfl)).pow_left a).dvd_of_dvd_mul_left d
    rw [List.map_cons,List.prod_cons,mul_left_comm]
    exact mul_dvd_mul (dvd_refl _) (ih h.2.peel e)

end Shortest
