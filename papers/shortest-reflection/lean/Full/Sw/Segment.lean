import Sw.Mark
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A bounded kernel computation of an interval product of odd primes. -/
namespace Shortest.Sieve
open Finset

def tree (h : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ)
    (fun s a => if a.testBit 0 then 1 else s)
    (fun d f s a =>
       let b := (1:ℕ) <<< d
       if a = ones (b+b) then 1 else
        f s (a &&& ones b) * f (s+b) (a >>> b))
    h

theorem tree_spec (s h a : ℕ) :
    tree h s a = ∏ i ∈ range (2^h), if a.testBit i then 1 else s+i := by
  induction h generalizing s a with
  | zero =>
    rw [pow_zero,prod_range_one,Nat.add_zero]
    rfl
  | succ h ih =>
    rw [show tree (h+1) s a = (let b := (1:ℕ) <<< h
         if a = ones (b+b) then 1 else
          tree h s (a &&& ones b) * tree h (s+b) (a >>> b)) by rfl]
    dsimp only
    rw [Nat.shiftLeft_eq,one_mul,pow_succ',two_mul]
    split
    next ha =>
      subst a
      symm
      exact prod_eq_one (fun i hi => by rw [test_ones,if_pos (decide_eq_true (mem_range.mp hi))])
    next =>
      rw [ih,ih,prod_range_add]
      congr 1
      · apply prod_congr rfl
        intro i hi
        simp [mem_range.mp hi]
      · apply prod_congr rfl
        intro i _
        rw [Nat.testBit_shiftRight,add_assoc]

def atPrime (i : ℕ) := if 2 < i ∧ Nat.Prime i then i else 1

def segment (s l : ℕ) := ∏ i ∈ range l, atPrime (s+i)
def J (x : ℕ) := segment 0 (x+1)

theorem segment_add (s l r : ℕ) : segment s (l+r) = segment s l * segment (s+l) r := by
  simp only [segment,prod_range_add,add_assoc]

def marked (h s l z : ℕ) : ℕ :=
  let w := ones (1 <<< h)
  (blocked s l z ||| (w <<< l)) &&& w

def compute (h s l z : ℕ) := tree h s (marked h s l z)

variable {s i h l z : ℕ}

theorem marked_spec (hw : i < 2^h) :
    (marked h s l z).testBit i = false ↔ i < l ∧ (blocked s l z).testBit i = false := by
  have he : i-l < 2^h := by omega
  simp only [marked,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,test_ones,
    Nat.shiftLeft_eq 1,one_mul,decide_eq_true he,decide_eq_true hw]
  by_cases e : i < l
  · simp [e, Nat.not_le.mpr e]
  · simp [e, Nat.le_of_not_gt e]

theorem compute_spec (hw : l ≤ 2^h) (hs : s=0 ∨ (2 < s ∧ z+1<s))
    (ht : s+l ≤ (z+2)^2) : compute h s l z = segment s l := by
  rw [compute,tree_spec,segment]
  let F := fun i => if (marked h s l z).testBit i then 1 else s+i
  have sub : range l ⊆ range (2^h) := range_mono hw
  change (∏ i ∈ range (2^h), F i) = _
  rw [← prod_subset sub (f:=F) (by
    intro i hi he
    have hh := marked_spec (s:=s) (l:=l) (z:=z) (mem_range.mp hi)
    have hb : (marked h s l z).testBit i = true := by
      by_contra hn
      exact he (mem_range.mpr (hh.mp (Bool.eq_false_iff.mpr hn)).1)
    simp only [F,hb,if_true])]
  apply prod_congr rfl
  intro i hi
  have hh := marked_spec (s:=s) (l:=l) (z:=z) (mem_range.mp (sub hi))
  rw [and_iff_right (mem_range.mp hi),test_prime (mem_range.mp hi) hs ht] at hh
  unfold F atPrime
  split
  next e => rw [if_neg (fun p => by have h := hh.mpr p; rw [e] at h; contradiction)]
  next e => rw [if_pos (hh.mp (Bool.eq_false_iff.mpr e))]

end Shortest.Sieve
