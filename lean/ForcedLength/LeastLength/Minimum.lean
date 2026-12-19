import LeastLength.OddPart
import LeastLength.Signs
import Mathlib.Data.Real.Sqrt

namespace LeastLength
open Finset

/-! The minimum is over all positive lengths, with no restriction
to lengths which already have the proposed factorization. -/

variable {k m n : ℕ} {C δ : ℝ}

def ShortLaw (k n : ℕ) := ∀ z < n, Ordinary k z → OddLaw k z
def Minima (k n : ℕ) := IsLeast {z | Ordinary k z} n ∧ IsLeast {z | Reflected k z} n

theorem first_odd (test : m = forced k (candidate k m)) : Odd m := by
  rw [test]
  exact factors_odd (fun _ hi => basket_valid hi)

theorem first_pos (test : m = forced k (candidate k m)) : 0 < m :=
  test.symm ▸ forced_pos k (candidate k m)

theorem no_shorter (hk : 0 < k) (test : m = forced k (candidate k m))
    (law : ShortLaw k (candidate k m)) {z : ℕ} (h : Ordinary k z) :
    candidate k m ≤ z := by
  apply le_of_not_gt
  intro small
  have hd := all_shorter hk h.1 small.le test (necessity h (law z small h))
  exact not_lt_of_ge (Nat.le_of_dvd h.1 hd) small

theorem attained_minimum (hk : 0 < k) (test : m = forced k (candidate k m))
    (law : ShortLaw k (candidate k m)) (yes : Reflected k (candidate k m)) :
    Minima k (candidate k m) :=
  ⟨⟨yes.ordinary,fun _ hz => no_shorter hk test law hz⟩,
    ⟨yes,fun _ hz => no_shorter hk test law (Reflected.ordinary hz)⟩⟩

def Fits (k n : ℕ) (C : ℝ) :=
  k * (1 + 1 / Real.sqrt (Real.log n)) ≤ (twoPart n : ℝ) ∧
  ceilingLaw k n (Real.log n - Real.log k + C)

/-- A local implication for this specific triple. For the analytic application
its proof must already account for scale and eventual thresholds. -/
def Supply (k n : ℕ) (C : ℝ) := Fits k n C → Reflected k n

theorem dyadic_fit (hm : 0 < m) (odd : Odd m)
    (slack : (1 + δ) * (k : ℝ) ≤ U k)
    (size : 1 / Real.sqrt (Real.log (candidate k m)) ≤ δ) :
    k * (1 + 1 / Real.sqrt (Real.log (candidate k m))) ≤ (twoPart (candidate k m) : ℝ) := by
  have tp : twoPart (candidate k m) = U k := dyadic_part hm odd
  rw [tp, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_left size _) (Nat.cast_nonneg _)) slack

theorem with_supply (hk : 0 < k) (test : m = forced k (candidate k m))
    (cost : ceilingLaw k (candidate k m) (Real.log (candidate k m) - Real.log k + C))
    (slack : (1 + δ) * (k : ℝ) ≤ U k)
    (size : 1 / Real.sqrt (Real.log (candidate k m)) ≤ δ)
    (law : ShortLaw k (candidate k m)) (supply : Supply k (candidate k m) C) :
    Minima k (candidate k m) :=
  attained_minimum hk test law
    (supply ⟨dyadic_fit (first_pos test) (first_odd test) slack size,cost⟩)

end LeastLength
