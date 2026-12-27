import LocalXII.Challenge

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

def origin (a : Anchor) := aim a / 4

def orient (a : Anchor) := if 4 * origin a < (height:ℤ)/2 then (1:ℤ) else -1

def center (a : Anchor) (r : ℕ) (h : Fin 11) :=
  origin a + orient a * r * (h.val+1:ℤ)

def spot (P : Batch → ℕ) (u : Item) := center u.1.1 (P u.1) u.2

def busy (S : Finset Batch) (P : Batch → ℕ) :=
  (S ×ˢ (univ : Finset (Fin 11))).image (spot P)

def free (B : Finset ℤ) (a : Anchor) (t : ℕ) :=
  ∀ i : Fin 11, center a t i ∉ B

def span := 500000

def top := 3906*span

theorem cap (a : Anchor) : 0 ≤ aim a ∧ aim a < height := by
  have t := a.1.isLt
  have s := a.2.isLt
  have l : (a.2.val:ℤ) < 4 := by omega
  unfold aim place height
  push_cast
  exact ⟨by positivity, mul_lt_mul_of_lt_of_le_of_pos_of_nonneg l
    (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 13) (show a.1.val ≤ 30 by omega))
    (by positivity) (by positivity)⟩

theorem inside (a : Anchor) (r : ℕ) (small : r ≤ top) (i : Fin 11) :
    0 ≤ center a r i ∧ center a r i < (13:ℤ)^30 := by
  obtain ⟨l,u⟩ := cap a
  unfold top span at small
  have step : (r:ℤ) * (i.val+1:ℤ) ≤ (3906*500000:ℤ)*11 :=
    mul_le_mul (by exact_mod_cast small) (by omega) (by positivity) (by positivity)
  have ss : 0 ≤ (r:ℤ) * (i.val+1:ℤ) := by positivity
  unfold center orient origin
  unfold height at u ⊢
  push_cast at u ⊢
  split <;> simp only [one_mul,neg_mul] <;> omega

theorem not_zero (a : Anchor) : orient a ≠ 0 := by
  unfold orient
  split <;> decide

theorem unique_stride (a : Anchor) (i : Fin 11) :
    Function.Injective fun r => center a r i := by
  intro r t e
  have f := mul_right_cancel₀ (by positivity : (i.val+1:ℤ) ≠ 0) (add_left_cancel e)
  exact_mod_cast mul_left_cancel₀ (not_zero a) f

theorem unique_in (a : Anchor) {r : ℕ} (p : 0 < r) :
    Function.Injective (center a r) := by
  intro i j e
  have t : (i.val+1:ℤ) = (j.val+1:ℤ) :=
    mul_left_cancel₀ (mul_ne_zero (not_zero a) (by positivity : (r:ℤ) ≠ 0)) (add_left_cancel e)
  exact Fin.ext (by omega)

theorem busy_bound (S : Finset Batch) (P : Batch → ℕ) :
    (busy S P).card ≤ 3906*11 := by
  have le : S.card ≤ 3906 := by
    simpa [Batch,Anchor,Fintype.card_prod] using card_le_univ S
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ le

end Tracks

end Demo

end
end LocalXII
