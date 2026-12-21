import Sw.Arithmetic

namespace Shortest
open Reflection

theorem three_room : Room 3 7 38602 168779537 := by
  intro i hi
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem thirty_one_room : Room 31 3 1151153 1028811986701 := by
  intro i hi
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl|rfl|rfl <;> decide

def wide_order (s ρ : ℕ) := 29791*(30*1151144+s+1)-1+ρ

theorem order_range {s ρ : ℕ} (h1 : 0 < s) (h2 : s < 31) (h3 : ρ < 29791) :
    1028811986701 ≤ wide_order s ρ ∧ wide_order s ρ ≤ 1028812880430 := by
  unfold wide_order
  omega

theorem order_split {k : ℕ} (hl : 1028811986701 ≤ k) (hu : k ≤ 1028812880430) :
    ∃ s ρ, 0 < s ∧ s < 31 ∧ ρ < 29791 ∧ k = wide_order s ρ := by
  let v := k-1028811986701
  refine ⟨v/29791+1,v%29791,?_⟩
  unfold wide_order v
  omega

variable {N s ρ : ℕ} {f : Word}

theorem three_low (le : N ≤ 3^38602) (hs : Signs N f) (ho : Vanishes N 168779537 f) :
    ∃ z, Profile 3 2187 38593 1 0 (poly N f) z :=
  primary (by decide : Nat.Prime 3) three_room (by decide) le le_rfl hs ho
    (by decide) (by decide) (by decide) (by decide)

theorem three_high (le : N ≤ 3^38602) (hs : Signs N f) (ho : Vanishes N 168781724 f) :
    ∃ z, Profile 3 2187 38593 2 0 (poly N f) z :=
  primary (by decide : Nat.Prime 3) three_room (by decide) le (by decide) hs ho
    (by decide) (by decide) (by decide) (by decide)

theorem thirty_one (h1 : 0 < s) (h2 : s < 31) (h3 : ρ < 29791)
    (le : N ≤ 31^1151153) (hs : Signs N f) (ho : Vanishes N (wide_order s ρ) f) :
    ∃ z, Profile 31 29791 1151147 s ρ (poly N f) z := by
  have hsize : 31^3*s+ρ+1151147*((31-1)*31^3) ≤
      cost 31 (exponent 31 3 0) 3 + wide_order s ρ := by
    rw [show cost 31 (exponent 31 3 0) 3 = 2651400 by decide]
    unfold wide_order
    omega
  exact primary (by decide : Nat.Prime 31) thirty_one_room (by decide) le
    (order_range h1 h2 h3).1 hs ho h1 h2 h3 hsize

end Shortest
