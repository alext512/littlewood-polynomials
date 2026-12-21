import Sw.Toll
import Symmetry.Shift

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {R : Type} [CommRing R] {a : Seq R}
variable {s : Finset ℕ} {d L : ℕ} {A : ℤ[X]}

def sweep (s : Finset ℕ) (g : ℕ → ℤ[X]) (b : ℕ) : ℤ[X] :=
  g 0 + ∑ j ∈ s, g j * X^(b*j)

/-- Eliminate an exponent at a time by subtracting consecutive dilation tests. -/
theorem remove (hs : 0 ∉ s) (g : ℕ → ℤ[X]) (base : ℕ)
    (test : ∀ i ≤ s.card, act (sweep s g (base+i)) a = 0) :
    act ((∏ j ∈ s, delta j) * g 0) a = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simpa [sweep] using test 0 le_rfl
  | @insert j s hj ih =>
    let f := fun t => (X^j - X^t) * g t
    have hh := ih (fun h => hs (mem_insert_of_mem h)) f
    have eq (b : ℕ) : sweep s f b =
        X^j * sweep (insert j s) g b - sweep (insert j s) g (b+1) := by
      rw [sweep,sweep,sweep,sum_insert hj,sum_insert hj]
      simp only [f,pow_zero,Nat.succ_mul,pow_add,mul_add,mul_sum]
      have hsum : ∑ t ∈ s, (X^j-X^t)*g t*X^(b*t) =
          ∑ t ∈ s, X^j*(g t*X^(b*t)) - ∑ t ∈ s, g t*(X^(b*t)*X^t) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro t _
        ring
      rw [hsum]; ring
    have n : (insert j s).card = s.card+1 := by simp [hj]
    have clear : act ((∏ j ∈ s, delta j) * f 0) a = 0 := by
      apply hh
      intro i hi
      rw [eq,act_sub,act_mul,test _ (by omega),Nat.add_assoc,test (i+1) (by omega),
        act_nil,sub_self]
    rw [prod_insert hj,mul_comm (delta j),mul_assoc]
    simpa only [f,pow_zero,delta] using clear

def orders (L : ℕ) := Icc 1 L

theorem orders_mem : d ∈ orders L ↔ 0 < d ∧ d ≤ L := mem_Icc

theorem orders_card (L : ℕ) : (orders L).card = L := by simp [orders]

theorem vanish (hA : A.natDegree ≤ L) (unit : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (test : ∀ b, 0 < b → b ≤ L+1 → act (A.comp (X^b)) a = 0) :
    act (∏ j ∈ orders L, delta j) a = 0 := by
  let g := fun t => C (A.coeff t)
  have no : 0 ∉ orders L := by simp [orders]
  have sweep_eq (b : ℕ) : sweep (orders L) g b = A.comp (X^b) := by
    have range_eq : range (L+1) = insert 0 (orders L) := by
      ext t
      rw [mem_insert,orders_mem,mem_range]
      omega
    have e : A = ∑ t ∈ range (L+1), C (A.coeff t) * X^t := by
      refine A.as_sum_range_C_mul_X_pow.trans ?_
      apply sum_subset (range_mono (Nat.succ_le_succ hA))
      intro i _ ne
      rw [mem_range] at ne
      simp [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]
    conv_rhs => lhs; rw [e]
    rw [range_eq,sum_insert no,add_comp,Polynomial.sum_comp]
    simp [sweep,g,pow_mul]
  have h := remove (a:=a) no g 1 (by
    intro i hi
    rw [sweep_eq]
    rw [orders_card] at hi
    exact test _ (by omega) (by omega))
  rcases unit with u|u
  · simpa [g,u] using h
  · rw [show g 0 = -1 by simp [g,u],mul_neg,mul_one,←zero_sub,act_sub,act_zero,
      sub_eq_zero] at h
    exact h.symm

end
end Shortest.Frequency
