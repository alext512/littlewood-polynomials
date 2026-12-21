import Sw.Probe
import Block14.Hits

open Finset Block14
namespace Grid31

/-- Mixed-radix encoding for a consecutive run of chosen sites. -/
def Proper (S B : Vec) (z : Word) (d n : ℕ) :=
  ∀ i < n, let b := nth B (d+i)
           let x := z (nth S (d+i))
           b ≤ 31 ∧ digit b x < b ∧ x = 1-(b:ℤ)+2*digit b x

variable {S B : Vec} {d n : ℕ} {x y : Word}

theorem units_succ : units B d (n+1) = units B d n * nth B (d+n) := rfl

theorem Proper.less (a : Proper S B x d (n+1)) : Proper S B x d n :=
  fun i hi => a i (by omega)

theorem Proper.bound (a : Proper S B x d n) : code S B x d n < units B d n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have prev := ih a.less
    have h := Nat.mul_le_mul_right (units B d n) (a n (by omega)).2.1
    rw [Nat.succ_mul] at h
    rw [code,units_succ,mul_comm (units B d n)]
    omega

theorem Proper.complement (a : Proper S B x d n) :
    code S B x d n + code S B (-x) d n + 1 = units B d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : digit (nth B (d+n)) (x (nth S (d+n))) +
        digit (nth B (d+n)) ((-x) (nth S (d+n))) + 1 = nth B (d+n) := by
      obtain ⟨_,i,j⟩ := a n (by omega)
      rw [Pi.neg_apply]
      simp only [digit] at i j ⊢
      omega
    rw [code,code,units_succ,mul_comm (units B d n)]
    have t := congrArg (· * units B d n) e
    simp only [add_mul,one_mul] at t
    have := ih a.less
    omega

theorem Proper.unique (a : Proper S B x d n) (c : Proper S B y d n)
    (eq : code S B x d n = code S B y d n) :
    ∀ i < n, x (nth S (d+i)) = y (nth S (d+i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lt := a.less.bound
    have rt := c.less.bound
    rw [code,code] at eq
    have same : digit (nth B (d+n)) (x (nth S (d+n))) =
        digit (nth B (d+n)) (y (nth S (d+n))) := by
      rcases lt_trichotomy (digit (nth B (d+n)) (x (nth S (d+n))))
          (digit (nth B (d+n)) (y (nth S (d+n)))) with l|h|g
      · have aux := Nat.mul_le_mul_right (units B d n) l
        rw [Nat.succ_mul] at aux
        omega
      · exact h
      · have aux := Nat.mul_le_mul_right (units B d n) g
        rw [Nat.succ_mul] at aux
        omega
    rw [same] at eq
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact (a i hi).2.2.trans (by rw [same]; exact (c i hi).2.2.symm)
    · exact ih a.less c.less (Nat.add_right_cancel eq) i e

end Grid31
