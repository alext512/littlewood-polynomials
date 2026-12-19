import Obstruction.Fold

namespace Obstruction
open Finset

/-! The finite conditions (4) and (5), including parity and size. -/

variable {p n s r : ℕ} {u z : Word}

structure Allowed (p n s r : ℕ) (z : Word) : Prop where
  balance : ∑ i ∈ range p, z i = 0
  parity : ∀ i < p, (2:ℤ) ∣ z i - size p n i
  bound : ∀ i < p, (p:ℤ)^s * |z i| ≤ size p n i
  vanish : ∀ t < r, (p:ℤ) ∣ column p z t

def Reads (p n s : ℕ) (u z : Word) :=
  ∀ i < p, signed p n u i = (p:ℤ)^s * z i

theorem signed_parity (h : Signs n u) (p i : ℕ) :
    (2:ℤ) ∣ signed p n u i - size p n i := by
  have a : (2:ℤ) ∣ ∑ j ∈ fiber p n i, (u j - 1) := by
    refine dvd_sum (fun j hj => ?_)
    rcases h j (mem_range.mp (mem_filter.mp hj).1) with e|e <;> rw [e] <;> decide
  simpa [sum_sub_distrib,signed,size] using a

theorem signed_bound (h : Signs n u) (p i : ℕ) : |signed p n u i| ≤ size p n i := by
  calc
    |signed p n u i| ≤ ∑ j ∈ fiber p n i, |u j| := abs_sum_le_sum_abs _ _
    _ = ∑ _j ∈ fiber p n i, (1:ℤ) := by
      apply sum_congr rfl
      intro j hj
      rcases h j (mem_range.mp (mem_filter.mp hj).1) with e|e <;> simp [e]
    _ = size p n i := by simp [size]

theorem Reads.total (d : Reads p n s u z) (hp : 0 < p) (h : ∑ i ∈ range n, u i = 0) :
    ∑ i ∈ range p, z i = 0 := by
  have a : (p:ℤ)^s * ∑ i ∈ range p, z i = 0 := by
    rw [mul_sum]
    calc
      _ = ∑ i ∈ range p, signed p n u i :=
        sum_congr rfl (fun i hi => (d i (mem_range.mp hi)).symm)
      _ = 0 := (regroup hp n u).trans h
  exact (mul_eq_zero.mp a).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne'))

theorem Reads.parity (d : Reads p n s u z) (odd : Odd p) (h : Signs n u)
    (i : ℕ) (hi : i < p) : (2:ℤ) ∣ z i - size p n i := by
  have a := signed_parity h p i
  rw [d _ hi] at a
  obtain ⟨q,hq⟩ := (odd.pow : Odd (p ^ s))
  have b : (p:ℤ)^s = 2 * (q:ℤ) + 1 := by exact_mod_cast hq
  have c : (2:ℤ) ∣ (p:ℤ)^s * z i - z i := ⟨q * z i,by rw [b]; ring⟩
  have e := dvd_sub a c
  rw [show (p:ℤ)^s * z i - size p n i - ((p:ℤ)^s * z i - z i) =
      z i - size p n i by ring] at e
  exact e

theorem Reads.bound (d : Reads p n s u z) (h : Signs n u)
    (i : ℕ) (hi : i < p) : (p:ℤ)^s * |z i| ≤ size p n i := by
  have a := signed_bound h p i
  rw [d _ hi, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)^s)] at a
  exact a

theorem necessary (hp : Nat.Prime p) (odd : Odd p) (hr : 0 < r) (le : r ≤ p)
    (h : Signs n u) (o : Order n u ((p-1)*s+r)) :
    ∃ z, Reads p n s u z ∧ Allowed p n s r z := by
  obtain ⟨z,d,a⟩ := quotient hp hr le o
  have read : Reads p n s u z := d
  exact ⟨z,read,read.total hp.pos (o.balance (by omega)),read.parity odd h,read.bound h,a⟩

end Obstruction
