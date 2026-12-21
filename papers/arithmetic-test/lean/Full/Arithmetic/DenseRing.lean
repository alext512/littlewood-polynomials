import Arithmetic.Dense

/-! Integer polynomial arithmetic by finite sums and convolution. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {p q : Vec} {P Q : ℤ[X]}

def plus (p q : Vec) : Vec :=
  tabulate (max p.length q.length + 1) fun i => entry p i + entry q i

def minus (p q : Vec) : Vec :=
  tabulate (max p.length q.length + 1) fun i => entry p i - entry q i

def times (p q : Vec) : Vec :=
  tabulate (p.length+q.length+1) fun i =>
    ∑ x ∈ antidiagonal i, entry p x.1 * entry q x.2

theorem Encodes.plus (hp : Encodes p P) (hq : Encodes q Q) :
    Encodes (plus p q) (P+Q) := by
  apply table_spec
  · exact (natDegree_add_le _ _).trans_lt (Nat.lt_succ_of_le (max_le_max hp.bound hq.bound))
  · intro i _
    rw [coeff_add,hp,hq]

theorem Encodes.minus (hp : Encodes p P) (hq : Encodes q Q) :
    Encodes (minus p q) (P-Q) := by
  apply table_spec
  · exact (natDegree_sub_le _ _).trans_lt (Nat.lt_succ_of_le (max_le_max hp.bound hq.bound))
  · intro i _
    rw [coeff_sub,hp,hq]

theorem Encodes.times (hp : Encodes p P) (hq : Encodes q Q) :
    Encodes (times p q) (P*Q) := by
  apply table_spec
  · exact natDegree_mul_le.trans_lt (Nat.lt_succ_of_le (Nat.add_le_add hp.bound hq.bound))
  · intro i _
    rw [coeff_mul]
    exact sum_congr rfl fun x _ => by rw [hp,hq]

def power (p : Vec) : ℕ → Vec
  | 0 => single 0
  | k+1 => times (power p k) p

theorem Encodes.power (hp : Encodes p P) (k : ℕ) : Encodes (power p k) (P^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one_spec
  | succ k ih => rw [pow_succ]; exact ih.times hp

def sumVec (f : ℕ → Vec) : ℕ → Vec
  | 0 => []
  | k+1 => plus (sumVec f k) (f k)

theorem sumVec_spec (f : ℕ → Vec) (F : ℕ → ℤ[X]) (hf : ∀ i, Encodes (f i) (F i)) (n : ℕ) :
    Encodes (sumVec f n) (∑ i ∈ range n, F i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact empty_spec
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.plus (hf _)

def prodVec (f : ℕ → Vec) : List ℕ → Vec
  | [] => single 0
  | i :: t => times (f i) (prodVec f t)

theorem prodVec_spec {f : ℕ → Vec} {F : ℕ → ℤ[X]} {s : List ℕ}
    (hu : s.Nodup) (hf : ∀ i ∈ s, Encodes (f i) (F i)) :
    Encodes (prodVec f s) (∏ i ∈ s.toFinset, F i) := by
  induction s with
  | nil => simpa [prodVec] using one_spec
  | cons i t ih =>
    rw [List.nodup_cons] at hu
    rw [List.toFinset_cons,prod_insert (by simpa using hu.1)]
    exact (hf i (by simp)).times (ih hu.2 (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

end Arithmetic.Machine
