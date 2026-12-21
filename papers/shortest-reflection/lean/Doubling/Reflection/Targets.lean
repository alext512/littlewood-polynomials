import Reflection.Arithmetic
import Reflection.Compel
import Reflection.Window

open Finset
namespace Reflection

/-- Product over odd primes through x, as in (3). -/
def J (x : ℕ) := ∏ p ∈ (range (x+1)).filter (fun p => p.Prime ∧ 3 ≤ p), p

def formula (g : ℕ → ℕ) :=
  2^28 * (g 42409 * g 139 * g 23 * g 7 * g 5 * g 3 ^ 2)

theorem odd_J (x : ℕ) : Odd (J x) := by
  apply prod_induction _ Odd (fun _ _ => Odd.mul) (by exact ⟨0,rfl⟩)
  intro p h
  obtain ⟨_,hp,ge⟩ := mem_filter.mp h
  exact hp.odd_of_ne_two (by omega)

theorem dyadic_mul (t x : ℕ) (h : Odd x) : (2^t*x).factorization 2 = t := by
  have gn : x ≠ 0 := by obtain ⟨a,e⟩ := h; omega
  have no := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp h)
  rw [Nat.factorization_mul (pow_ne_zero t (by decide : (2:ℕ) ≠ 0)) gn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd no, add_zero,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

theorem dyadic_part (g : ℕ → ℕ) (h : ∀ x, Odd (g x)) : (formula g).factorization 2 = 28 :=
  dyadic_mul 28 _ ((((((h 42409).mul (h 139)).mul (h 23)).mul
    (h 7)).mul (h 5)).mul ((h 3).pow (n := 2)))

/-- The arithmetic and existence inputs of the manuscript's length result. -/
theorem eq4 {N D : ℕ} (res : N % (6*2187) = 2*2187)
    (bound : 100*N < 168*((3*2187)*D))
    (compel : Compulsory N 168779537)
    (low : LowLaw N 2187 D 168779537)
    (high : HighLaw N 2187 D 168781723)
    (hit : ∀ r, 168779537 ≤ r → r ≤ 168781723 → Supplied N r) :
    (∀ r, 168779537 ≤ r → r ≤ 168781723 → Four N r) ∧
    Maximum N 168781723 ∧
    ((Icc 168779537 168781723).filter (fun r => Even r)).card = 1093 := by
  have hm : Odd 2187 := ⟨1093,rfl⟩
  obtain ⟨a,b⟩ := interval (from_six hm res bound) low high compel (by decide) hit
  exact ⟨a,b,even_count⟩

open Classical in
def Result (N D : ℕ) :=
  N % (6*2187) = 2*2187 → 100*N < 168*((3*2187)*D) →
  Tests N 168779537 → LowLaw N 2187 D 168779537 → HighLaw N 2187 D 168781723 →
  (∀ r, 168779537 ≤ r → r ≤ 168781723 → Supplied N r) →
  (∀ r, 168779537 ≤ r → r ≤ 168781723 → Four N r) ∧ Maximum N 168781723 ∧
    ((Icc 168779537 168781723).filter (fun r => ¬ Possible r false true N)).card = 1093

theorem from_tests {N : ℕ} (D : ℕ) (dy : N.factorization 2 = 28) : Result N D := by
  intro res bound check low high hit
  have pos := (from_six (show Odd 2187 from ⟨1093,rfl⟩) res bound).length_pos
  obtain ⟨a,b,_⟩ := eq4 res bound (check.compulsory pos dy) low high hit
  exact ⟨a,b,failing_count pos a⟩

theorem at_product : Result (formula J) (3^(38587+6)) :=
  from_tests _ (dyadic_part J odd_J)

end Reflection
