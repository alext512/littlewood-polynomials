import LocalXII.NormalizeE
import Arithmetic.Collision

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {m k : ℕ}

def amount (f : Bits m) (h : ℕ) :=
  ∑ i ∈ range m, i.choose h * (indicator f i).toNat

theorem amount_bound (f : Bits m) (h : ℕ) :
    amount f h ≤ m^(h+1) := by
  refine le_trans (b := ∑ i ∈ range m, i.choose h) ?_ ?_
  · apply sum_le_sum
    intro i _
    rcases indicator_values f i with hi|hi <;> simp [hi]
  rw [sum_choices]
  exact Nat.choose_le_pow _ _

theorem amount_eq (f : Bits m) (h : ℕ) :
    (taylor (1:ℤ) (binary f)).coeff h = (amount f h:ℤ) := by
  rw [taylor_coeff,amount,Nat.cast_sum]
  simp only [binary,wordPoly,map_sum,C_mul_X_pow_eq_monomial,hasseDeriv_monomial,
    eval_finset_sum,eval_monomial,one_pow,mul_one,Nat.cast_mul]
  apply sum_congr rfl
  intro i _
  rcases indicator_values f i with hi|hi <;> simp [hi]

def responseSpace (m k : ℕ) := ∏ j ∈ range (k+1), (1 + m^(j+1))

abbrev Response (m k : ℕ) := (j : Fin (k+1)) → Fin (1 + m^(j.val+1))

def response (f : Bits m) (k : ℕ) : Response m k := fun j =>
  ⟨amount f j.val,by have := amount_bound f j.val; omega⟩

theorem collision_bins (less : responseSpace m k < 2^m) :
    ∃ Q : ℤ[X], Relation Q (k+1) ∧ Q.natDegree ≤ m-1 := by
  have count : Fintype.card (Response m k) < Fintype.card (Bits m) := by
    simp only [Response,Bits,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 + m^(j+1))]
    simpa only [prod_const,card_univ,Fintype.card_fin] using less
  obtain ⟨f,g,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun f => response f k) count
  refine ⟨binary f-binary g,⟨sub_ne_zero.mpr (fun e => ne (binary_inj e)),?_,?_⟩,
    (natDegree_sub_le _ _).trans (max_le (word_degree _ _) (word_degree _ _))⟩
  · intro j
    rw [coeff_sub,binary_coeff,binary_coeff]
    rcases indicator_values f j with h|h <;> rcases indicator_values g j with h'|h' <;>
      rw [h,h'] <;> norm_num
  · rw [at_one_dvd]
    intro i hi
    have same : amount f i = amount g i := congrArg Fin.val (congrFun eq ⟨i,hi⟩)
    rw [map_sub,coeff_sub,amount_eq,amount_eq,same,sub_self]

end Spec

end
end LocalXII
