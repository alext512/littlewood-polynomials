import LeastLength.Minimum
import LeastLength.Exact
import LeastLength.Dyadic

namespace LeastLength
open Finset

/-! Two ways to certify the same minimum. Only the odd-prime law
on shorter lengths and the local witness implication are supplied. -/

variable {k m B : ℕ} {C δ : ℝ}

/-- The two tests from §25. Neither the graph nor an asymptotic
cutoff is an extra input. -/
theorem integer_minimum (hk : 0 < k) (hb : 0 < B)
    (test : m = forced k (candidate k m))
    (ok : checked k m (candidate k m) B)
    (slack : (1 + δ) * (k : ℝ) ≤ U k)
    (size : 1 / Real.sqrt (Real.log (candidate k m)) ≤ δ)
    (law : ShortLaw k (candidate k m))
    (supply : Supply k (candidate k m) (Real.log B)) :
    Minima k (candidate k m) :=
  with_supply hk test ((finite_exact hk (first_pos test) hb test).mp ok)
    slack size law supply

/-- Conditions (27)–(28), with the actual finite margin required in (8). -/
theorem graph_minimum (hk : 0 < k) (hm : 0 < m)
    (slack : (1 + δ) * (k : ℝ) ≤ U k)
    (size : 1 / Real.sqrt (Real.log (candidate k m)) ≤ δ)
    (scale : mu k ≤ Real.log (candidate k m) - Real.log k + C)
    (e : Real.log m = minus (k / Real.log (candidate k m)))
    (f : Real.log m = minus (k / mu k))
    (law : ShortLaw k (candidate k m))
    (supply : Supply k (candidate k m) C) :
    Minima k (candidate k m) := by
  obtain ⟨test,cap⟩ := plateau hk hm scale e f
  exact with_supply hk test cap slack size law supply

/-- Arithmetic conclusions available even without a single sign witness. -/
theorem certificate (hk : 0 < k) (hb : 0 < B)
    (test : m = forced k (candidate k m)) :
    Odd m ∧ 2*k ≤ candidate k m ∧
    twoPart (candidate k m) = U k ∧
    (∀ r : Row, Valid r → (power r ∣ m ↔ candidate k m ^ ph r < r.1 ^ k)) ∧
    (∀ p : ℕ, Nat.Prime p → 2 < p →
      missing (candidate k m) p = missing m p ∧ ¬power (missing m p) ∣ m ∧
      ∀ a : ℕ, p^a ∣ m ↔ a < (missing m p).2) ∧
    (checked k m (candidate k m) B ↔
      ceilingLaw k (candidate k m) (Real.log (candidate k m) - Real.log k + Real.log B)) ∧
    mu k ≤ Real.log (candidate k m) ∧ Real.log m ≤ mu k := by
  have hm := first_pos test
  have odd := first_odd test
  exact ⟨odd,twice hk hm test,dyadic_part hm odd,
    fun _ hr => exact_threshold hk hm test hr,
    fun _ hp h => ⟨unchanged hm hp h,first_missing hm hp⟩,
    finite_exact hk hm hb test,graph_bounds hk hm test⟩

end LeastLength
