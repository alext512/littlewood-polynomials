import SignReserve.Column
import SignReserve.Dilation

namespace SignReserve
open Finset Polynomial
noncomputable section

def Bit (z : ℤ) := z = 1 ∨ z = -1
def SignedOn {r : ℕ} (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r) :=
  ∃ f : ℕ → ℤ, (∀ i ∈ S, Bit (f i)) ∧ ∑ i ∈ S, f i • V i = x

theorem Bit.neg {x : ℤ} (h : Bit x) : Bit (-x) := by unfold Bit at *; omega
theorem Bit.mul {x y : ℤ} (h : Bit x) (g : Bit y) : Bit (x*y) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> unfold Bit <;> decide
theorem Bit.sq {x : ℤ} (h : Bit x) : x*x = 1 := by rcases h with rfl|rfl <;> decide
theorem Bit.abs {x : ℤ} (h : Bit x) : |x| = 1 := by rcases h with rfl|rfl <;> decide

/-- Use the far coefficient when the room lies to the left of the anchor.
The step of the expansion itself is always positive. -/
def edge (d n j : ℕ) : ℕ := if 2*j < n then 0 else d
def count (d n : ℕ) := (n-1)/(2*d)
def base (d n j t : ℕ) := j - edge d n j * (t+1)
def hit (d n j t i : ℕ) := base d n j t + i*(t+1)

def active (L : ℤ[X]) (d n j : ℕ) :=
  (((range (d+1)).erase (edge d n j)).filter fun i => L.coeff i ≠ 0)
def sites (L : ℤ[X]) (d n j t : ℕ) := (active L d n j).image (hit d n j t)
def weight (L : ℤ[X]) (d n j i : ℕ) := - L.coeff (edge d n j) * L.coeff i

variable {L G : ℤ[X]} {d n j t : ℕ}

theorem Signed.endpoint (h : Signed L d) (n j : ℕ) : Bit (L.coeff (edge d n j)) := by
  unfold edge
  split
  · exact Or.inl h.constant
  · rw [← h.degree,coeff_natDegree]
    exact h.top

theorem edge_mem (d n j : ℕ) : edge d n j ∈ range (d+1) := by
  rw [mem_range,edge]; split <;> omega

theorem active_bound (L : ℤ[X]) (d n j : ℕ) : (active L d n j).card ≤ d := by
  apply (card_filter_le _ _).trans
  rw [card_erase_of_mem (edge_mem _ _ _),card_range]
  omega

theorem active_bit (h : Signed L d) (i : ℕ) (hi : i ∈ active L d n j) :
    Bit (weight L d n j i) :=
  (h.endpoint n j).neg.mul ((h.small i).resolve_left (mem_filter.mp hi).2)

theorem span_bound (ht : t < count d n) : 2*d*(t+1) ≤ n-1 :=
  (Nat.mul_le_mul_left (2*d) (show t+1 ≤ (n-1)/(2*d) from ht)).trans
    (Nat.mul_div_le _ _)

theorem base_add (ht : t < count d n) (j : ℕ) :
    base d n j t + edge d n j * (t+1) = j := by
  unfold base
  apply Nat.sub_add_cancel
  unfold edge
  split
  · simp
  · have a := span_bound ht
    rw [mul_assoc] at a
    omega

theorem hit_edge (ht : t < count d n) (j : ℕ) : hit d n j t (edge d n j) = j :=
  base_add ht j

theorem hit_lt (ht : t < count d n) (hj : j < n) {i : ℕ} (hi : i ≤ d) :
    hit d n j t i < n := by
  have a := span_bound ht
  rw [mul_assoc] at a
  have m := Nat.mul_le_mul_right (t+1) hi
  have b := base_add ht j
  unfold hit
  unfold edge at b
  split at b <;> omega

theorem hit_inj (d n j t : ℕ) : Function.Injective (hit d n j t) := by
  intro i k e
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) (Nat.add_left_cancel e)

theorem hit_stride {i t' : ℕ} (ne : i ≠ edge d n j) (ht : t < count d n)
    (ht' : t' < count d n) (eq : hit d n j t i = hit d n j t' i) : t = t' := by
  have e := base_add ht j
  have e' := base_add ht' j
  unfold hit at eq
  rcases lt_or_gt_of_ne ne with a|a
  · have k : (edge d n j-i)*(t+1) = (edge d n j-i)*(t'+1) := by
      rw [Nat.sub_mul,Nat.sub_mul]
      omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt a) k)
  · have k : (i-edge d n j)*(t+1) = (i-edge d n j)*(t'+1) := by
      rw [Nat.sub_mul,Nat.sub_mul]
      omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt a) k)

theorem sites_in (L : ℤ[X]) (ht : t < count d n) (hj : j < n) :
    sites L d n j t ⊆ range n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (hit_lt ht hj (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp (mem_filter.mp hi).1).2)))

theorem sites_card (L : ℤ[X]) (d n j t : ℕ) : (sites L d n j t).card ≤ d :=
  card_image_le.trans (active_bound L d n j)

end
end SignReserve
