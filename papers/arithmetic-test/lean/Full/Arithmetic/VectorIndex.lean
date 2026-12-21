import Arithmetic.BaseComponent

/-! The involution on a cyclic vector. A single common shift makes every
fixed entry away from the grade's central monomial zero. -/
namespace Arithmetic.Component
open Finset
noncomputable section

def flip (l J i : ℕ) := (l-i)%J

variable {l J i : ℕ}

theorem flip_lt (hj : 0 < J) (l i : ℕ) : flip l J i < J :=
  Nat.mod_lt _ hj

theorem flip_flip (hl : J-1 ≤ l) (hi : i < J) : flip l J (flip l J i) = i := by
  have he := Nat.mod_add_div (l-i) J
  unfold flip
  rw [show l-((l-i)%J) = i + J*((l-i)/J) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem flip_sum {R : Type} [AddCommMonoid R] (hj : 0 < J) (hl : J-1 ≤ l) (v : ℕ → R) :
    ∑ i ∈ range J, v (flip l J i) = ∑ i ∈ range J, v i := by
  have h1 (i) (_ : i ∈ range J) := mem_range.mpr (flip_lt hj l i)
  have h2 (i) (hi : i ∈ range J) := flip_flip hl (mem_range.mp hi)
  exact sum_nbij' (flip l J) (flip l J) h1 h1 h2 h2 fun _ _ => rfl

theorem fixed_positions (hl : J-1 ≤ l) (hi : i < J) (h : flip l J i = i) :
    (l%2 = 0 ∧ i = (l/2)%J) ∨ (J ≤ l ∧ i = ((l-J)/2)%J) := by
  have he := Nat.mod_add_div (l-i) J
  unfold flip at h
  rw [h] at he
  rcases Nat.even_or_odd ((l-i)/J) with ⟨r,hr⟩|⟨r,hr⟩
  · rw [hr,mul_add] at he
    left
    refine ⟨by omega,?_⟩
    rw [show l/2 = i+J*r by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  · rw [hr,mul_add,mul_one,mul_left_comm] at he
    right
    refine ⟨by omega,?_⟩
    rw [show (l-J)/2 = i+J*r by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem middle_fixed (hj : 0 < J) (he : l%2 = 0) : flip l J ((l/2)%J) = (l/2)%J := by
  have h := Nat.mod_add_div (l/2) J
  unfold flip
  rw [show l-(l/2)%J = (l/2)%J+J*(2*((l/2)/J)) by rw [mul_left_comm J]; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.mod_lt _ hj)]

def shifted (l J : ℕ) (v : ℕ → ℤ) (i : ℕ) := v i - v (((l-J)/2)%J)

def select (l J : ℕ) (v : ℕ → ℤ) (i : ℕ) :=
  if i < flip l J i then shifted l J v i else 0

def middle (l J : ℕ) (v : ℕ → ℤ) :=
  if l%2 = 0 then shifted l J v ((l/2)%J) else 0

theorem fixed_zero (hl : J-1 ≤ l) (v : ℕ → ℤ) (hi : i < J)
    (h : flip l J i = i) (h' : ¬(l%2 = 0 ∧ i = (l/2)%J)) :
    shifted l J v i = 0 := by
  obtain ⟨_,he⟩ := (fixed_positions hl hi h).resolve_left h'
  rw [shifted,he,sub_self]

theorem vector_split (hl : J-1 ≤ l) (v : ℕ → ℤ)
    (hv : ∀ i < J, v (flip l J i) = v i) (hi : i < J) :
    shifted l J v i = select l J v i + select l J v (flip l J i) +
      (if i = (l/2)%J then middle l J v else 0) := by
  have hj : 0 < J := by omega
  have he : shifted l J v (flip l J i) = shifted l J v i := by
    rw [shifted,shifted,hv i hi]
  by_cases hh : flip l J i = i
  · have hae : select l J v i = 0 := by rw [select,hh,if_neg (lt_irrefl _)]
    rw [hh,hae,zero_add,zero_add]
    by_cases h : l%2 = 0 ∧ i = (l/2)%J
    · rw [if_pos h.2,middle,if_pos h.1,h.2]
    · rw [fixed_zero hl v hi hh h]
      split
      · rename_i h'
        rw [middle,if_neg (fun hg => h ⟨hg,h'⟩)]
      · rfl
  have hz : (if i = (l/2)%J then middle l J v else 0) = 0 := by
    split
    · rename_i h
      rw [middle,if_neg (fun h' => hh (by rw [h,middle_fixed hj h']))]
    · rfl
  rw [hz,add_zero,select,select,flip_flip hl hi,he]
  rcases lt_or_gt_of_ne hh with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),zero_add]
  · rw [if_pos h,if_neg (not_lt.mpr h.le),add_zero]

end
end Arithmetic.Component
