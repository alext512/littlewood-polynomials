import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

open Finset Equiv

/-! Alternating sums on tuples. The transposition acts on the slots, on the right. -/
namespace Transport

abbrev Rearr (d : ℕ) := Perm (Fin d)

variable {d : ℕ}

def parity (σ : Rearr d) : ℤ := (Perm.sign σ : ℤ)

theorem parity_unit (σ : Rearr d) : parity σ = 1 ∨ parity σ = -1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [parity, h]

theorem parity_id : parity (1 : Rearr d) = 1 := by simp [parity]

theorem parity_swap (σ : Rearr d) {i j : Fin d} (h : i ≠ j) :
    parity (σ * swap i j) = -parity σ := by
  simp [parity, Perm.sign_mul, Perm.sign_swap h]

theorem distinct_sum (s : Finset ℕ) : s.card.choose 2 ≤ ∑ t ∈ s, t := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | @step a s hs ih =>
    have hcard : s.card ≤ a := by
      have sub : s ⊆ range a := fun x hx => mem_range.mpr (hs x hx)
      simpa only [card_range] using card_le_card sub
    have ha : a ∉ s := fun ha => (lt_irrefl a) (hs a ha)
    rw [sum_insert ha, card_insert_of_not_mem ha, Nat.choose_succ_succ _ 1, Nat.choose_one_right]
    exact Nat.add_le_add hcard ih

theorem repeated_slot (e : Fin d → ℕ) (h : (∑ i, e i) < d.choose 2) :
    ∃ i j, i ≠ j ∧ e i = e j := by
  by_contra ht
  have he : Function.Injective e := by
    intro i j hij
    by_contra hn
    exact ht ⟨i, j, hn, hij⟩
  have bound := distinct_sum (univ.image e)
  rw [card_image_of_injective _ he, card_univ, Fintype.card_fin,
    sum_image (fun _ _ _ _ h' => he h')] at bound
  exact (not_le_of_gt h) bound

def monomial (x : Fin d → ℤ) (e : Fin d → ℕ) (σ : Rearr d) : ℤ :=
  ∏ i, x (σ i) ^ e i

theorem same_monomial (x : Fin d → ℤ) (e : Fin d → ℕ) (σ : Rearr d)
    {i j : Fin d} (h : e i = e j) :
    monomial x e (σ * swap i j) = monomial x e σ := by
  have he (l : Fin d) : e (swap i j l) = e l := by
    by_cases hi : l = i
    · subst l
      rw [swap_apply_left, h]
    by_cases hj : l = j
    · subst l
      rw [swap_apply_right, h]
    rw [swap_apply_of_ne_of_ne hi hj]
  unfold monomial
  simpa only [Perm.mul_apply, he] using Equiv.prod_comp (swap i j) (fun l => x (σ l) ^ e l)

theorem alternation (x : Fin d → ℤ) (e : Fin d → ℕ) (h : (∑ i, e i) < d.choose 2) :
    ∑ σ : Rearr d, parity σ * monomial x e σ = 0 := by
  obtain ⟨i, j, hij, he⟩ := repeated_slot e h
  let f (σ : Rearr d) := parity σ * monomial x e σ
  have flip (σ : Rearr d) : f (σ * swap i j) = -f σ := by
    simp only [f, parity_swap σ hij, same_monomial x e σ he, neg_mul]
  have cancel : -(∑ σ, f σ) = ∑ σ, f σ := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulRight (swap i j))
    exact fun σ => (flip σ).symm
  change (∑ σ, f σ) = 0
  omega

end Transport
