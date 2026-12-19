import Obstruction.Residues

namespace Obstruction
open Finset

/-! The two possible locations of the eighteen classes of odd size. -/

variable {n s i j : ℕ} {u z : Word}

def offset (n : ℕ) := if n % 29 = 18 then 0 else 11
def Inside (n i : ℕ) := offset n ≤ i ∧ i < offset n + 18
instance (n i : ℕ) : Decidable (Inside n i) := by unfold Inside; infer_instance

structure Layout (n s : ℕ) : Prop where
  even : n % 2 = 0
  residue : n % 29 = 18 ∨ n % 29 = 11
  floor : ∀ i < 29, (29:ℤ)^s ≤ size 29 n i
  ceiling : ∀ i < 29, (size 29 n i : ℤ) < 2 * 29^s

theorem size_formula (n : ℕ) (hi : i < 29) :
    size 29 n i = n/29 + if i < n%29 then 1 else 0 := by
  let l := n/29 + if i < n%29 then 1 else 0
  change (fiber 29 n i).card = l
  rw [← card_range l]
  apply card_bij (fun j _ => j / 29)
  · intro j hj
    rw [fiber, mem_filter, mem_range] at hj
    rw [mem_range]
    unfold l
    split <;> omega
  · intro j hj k hk e
    rw [fiber, mem_filter] at hj hk
    omega
  · intro j hj
    rw [mem_range] at hj
    unfold l at hj
    refine ⟨29*j+i,?_,by omega⟩
    rw [fiber, mem_filter, mem_range]
    split at hj <;> omega

theorem from_length (even : n % 2 = 0) (rem : n%29 = 18 ∨ n%29 = 11)
    (lo : 29*29^s ≤ n) (hi : n + 29 ≤ 58*29^s) : Layout n s := by
  refine ⟨even,rem,?_,?_⟩
  · intro a ha
    rw [size_formula n ha]
    have b : 29^s ≤ n/29 := by omega
    exact_mod_cast b.trans (Nat.le_add_right _ _)
  · intro a ha
    have d : size 29 n a < 2*29^s := by
      rw [size_formula n ha]
      split <;> omega
    exact_mod_cast d

theorem Layout.parity (h : Layout n s) (hi : i < 29) :
    (size 29 n i) % 2 = if Inside n i then 1 else 0 := by
  have a := h.even
  have b := h.residue
  rw [size_formula n hi]
  unfold Inside offset
  split_ifs <;> omega

theorem offset_cases (n : ℕ) : offset n = 0 ∨ offset n = 11 := by
  unfold offset
  split <;> simp

theorem slot (n : ℕ) (h : j < 18) : offset n + j < 29 := by
  have := offset_cases n
  omega

theorem mirrored (h : Layout n s) (hj : j < 18) (a : ℕ)
    (ha : a ∈ fiber 29 n (offset n+j)) :
    n-1-a ∈ fiber 29 n (offset n+(17-j)) := by
  have b := h.residue
  rw [fiber, mem_filter, mem_range] at ha ⊢
  unfold offset at ha ⊢
  split_ifs at ha ⊢ <;> omega

theorem signed_mirror (h : Layout n s) (hj : j < 18) (symm : Symmetric n u) :
    signed 29 n u (offset n+j) = signed 29 n u (offset n+(17-j)) := by
  apply sum_bij (fun a _ => n-1-a)
  · exact mirrored h hj
  · intro a ha b hb e
    have a1 := mem_range.mp (mem_filter.mp ha).1
    have b1 := mem_range.mp (mem_filter.mp hb).1
    omega
  · intro b hb
    have b1 := mem_range.mp (mem_filter.mp hb).1
    have h2 := mirrored h (by omega : 17-j < 18) b hb
    rw [show 17-(17-j)=j by omega] at h2
    exact ⟨n-1-b,h2,by omega⟩
  · intro a ha
    exact (symm a (mem_range.mp (mem_filter.mp ha).1)).symm

theorem reads_mirror (h : Layout n s) (d : Reads 29 n s u z) (symm : Symmetric n u)
    (hj : j < 18) : z (offset n+(17-j)) = z (offset n+j) := by
  have e := signed_mirror h hj symm
  rw [d _ (slot _ hj), d _ (slot _ (by omega : 17-j < 18))] at e
  exact mul_left_cancel₀ (by positivity : (29:ℤ)^s ≠ 0) e.symm

end Obstruction
