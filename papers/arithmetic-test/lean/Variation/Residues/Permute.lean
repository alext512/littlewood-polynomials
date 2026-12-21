import Residues.Slots
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open Finset
namespace Residues

theorem over_range {α K : Type*} [AddCommMonoid K]
    (m : ℕ) (s : Finset α) (i : ℕ → α) (f : α → K)
    (cnt : s.card = m) (maps : ∀ a < m, i a ∈ s)
    (sep : ∀ a < m, ∀ b < m, i a = i b → a = b) :
    (∑ a ∈ range m, f (i a)) = ∑ x ∈ s, f x := by
  classical
  have inj : Set.InjOn i (range m : Finset ℕ) := by
    intro a ha b hb
    exact sep a (mem_range.mp ha) b (mem_range.mp hb)
  have incl : (range m).image i ⊆ s := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact maps a (mem_range.mp ha)
  have eq := eq_of_subset_of_card_le incl
    (by rw [cnt,card_image_of_injOn inj,card_range])
  exact (sum_image inj).symm.trans (congrArg (fun t => ∑ y ∈ t, f y) eq)

variable {J p q : ℕ} {K : Type*} [AddCommMonoid K]

theorem single_sum (hp : 0 < p) (cop : J.Coprime p) (x : ℤ) (f : ℕ → K) :
    (∑ d ∈ range p, f (res p (site J x d))) = ∑ a ∈ range p, f a := by
  apply over_range p (range p) (fun d => res p (site J x d)) f (card_range _)
  · exact fun _ _ => mem_range.mpr (res_lt hp _)
  · exact fun _ ha _ hb e => (cancels hp cop e).eq_of_lt_of_lt ha hb

theorem product_sum (hp : 0 < p) (hq : 0 < q)
    (jp : J.Coprime p) (jq : J.Coprime q) (pq : p.Coprime q)
    (x : ℤ) (f : ℕ → ℕ → K) :
    (∑ d ∈ range (p*q), f (res p (site J x d)) (res q (site J x d))) =
      ∑ a ∈ range p, ∑ b ∈ range q, f a b := by
  rw [← sum_product']
  apply over_range (p*q) (range p ×ˢ range q)
    (fun d => (res p (site J x d),res q (site J x d))) (fun a => f a.1 a.2)
  · rw [card_product,card_range,card_range]
  · exact fun _ _ => mem_product.mpr ⟨mem_range.mpr (res_lt hp _),mem_range.mpr (res_lt hq _)⟩
  · exact fun _ ha _ hb => pair_slots hp hq jp jq pq ha hb

end Residues
