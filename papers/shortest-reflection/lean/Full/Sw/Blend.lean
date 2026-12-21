import Sw.Blot

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {m d e k : ℕ} {F G : ℤ[X]}

theorem gap_product {a b u v : ℤ}
    (pa : 0 ≤ a) (pv : 0 ≤ v) (ca : a ≤ u)
    (x : (m:ℤ)*(u-a) ≤ 3*d*u) (y : (m:ℤ)*(v-b) ≤ 3*e*v) :
    (m:ℤ)*(u*v-a*b) ≤ 3*↑(d+e:ℕ)*(u*v) := by
  push_cast
  have t := mul_le_mul_of_nonneg_right ca (mul_nonneg
    (mul_nonneg (by decide : (0:ℤ) ≤ 3) (Int.natCast_nonneg e)) pv)
  linarith [mul_le_mul_of_nonneg_right x pv,mul_le_mul_of_nonneg_left y pa]

def Filter.product (f : Filter m d F) (g : Filter m e G) : Filter m (d+e) (F*G) where
  top := f.top*g.top
  kernel := f.kernel*g.kernel
  cost := natDegree_mul_le.trans (by rw [Nat.mul_add]; exact Nat.add_le_add f.cost g.cost)
  clears := mul_dvd_mul f.clears g.clears
  positive := mul_pos f.positive g.positive
  base := by rw [mul_coeff_zero]; exact mul_nonneg f.base g.base
  cheap := by
    rw [mul_coeff_zero]
    exact mul_le_mul f.cheap g.cheap g.base f.positive.le
  gap := by rw [mul_coeff_zero]; exact gap_product f.base g.positive.le f.cheap f.gap g.gap
  contracts P := by
    rw [mul_assoc,mul_pow,mul_assoc]
    exact (f.contracts _).trans (mul_le_mul_of_nonneg_left (g.contracts _) (sq_nonneg _))

def Filter.change (f : Filter m d F) (h : G ∣ F) (w : d ≤ e) : Filter m e G where
  top := f.top
  kernel := f.kernel
  cost := f.cost.trans (Nat.mul_le_mul_left m w)
  clears := h.trans f.clears
  positive := f.positive
  base := f.base
  cheap := f.cheap
  gap := f.gap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast w) (by decide : (0:ℤ) ≤ 3)) f.positive.le)
  contracts := f.contracts

def unit (m : ℕ) : Filter m 0 1 where
  top := 1
  kernel := 1
  cost := by simp
  clears := dvd_refl _
  positive := by decide
  base := by simp
  cheap := by simp
  gap := by simp
  contracts P := by simp

theorem Filter.power (f : Filter m d F) (k : ℕ) :
    Nonempty (Filter m (d*k) (F^k)) := by
  induction k with
  | zero => rw [pow_zero,mul_zero]; exact ⟨unit _⟩
  | succ k ih =>
    obtain ⟨g⟩ := ih
    rw [Nat.mul_succ,pow_succ]
    exact ⟨g.product f⟩

theorem collect {α : Type} (I : Finset α) (P : α → ℤ[X])
    (q : ∀ i ∈ I, Nonempty (Filter m d (P i))) :
    Nonempty (Filter m (I.card*d) (∏ i ∈ I, P i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,zero_mul]; exact ⟨unit _⟩
  | @insert x I p ih =>
    obtain ⟨v⟩ := q x (mem_insert_self ..)
    obtain ⟨g⟩ := ih fun i e => q i (mem_insert_of_mem e)
    rw [prod_insert p,card_insert_of_not_mem p,Nat.succ_mul,add_comm]
    exact ⟨v.product g⟩

end Smooth

end
end Shortest.Frequency
