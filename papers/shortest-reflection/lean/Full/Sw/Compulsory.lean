import Sw.Gap
import Sw.Bulks

/-! Integer comparisons for both largest primes. The rational power
step keeps the two trillion-bit exponents symbolic. -/
namespace Shortest
open Edge Reflection Sieve

set_option exponentiation.threshold 6200000
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem prime_test {p : ℕ} (a : 2 ≤ p) (e : p < 2026^2)
    (test : ∀ i j : Fin 45, ¬ 2+i.val*45+j.val ∣ p) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨a,?_⟩
  intro m hm le
  have sm : Nat.sqrt p < 2026 := Nat.sqrt_lt.mpr (by rwa [←sq])
  have x := test ⟨(m-2)/45,by omega⟩ ⟨(m-2)%45,by omega⟩
  dsimp only at x
  rwa [show 2+(m-2)/45*45+(m-2)%45=m by omega] at x

theorem prime_large : Nat.Prime 3953353 :=
  prime_test (by decide) (by decide) (by decide +kernel)

theorem prime_small : Nat.Prime 42409 :=
  prime_test (by decide) (by decide) (by decide +kernel)

variable {n : ℕ} {u : Word}

theorem top11 (s : Signs n u) (o : Vanishes n 1028811986701 u)
    (le : n ≤ 11*large) : 3953353 ∣ n := by
  have b : 11*hi largeBox+3953353 ≤ 351*3953353^260238 := by decide +kernel
  have l : n+3953353 ≤ 351*3953353^260238 :=
    (Nat.add_le_add_right (le.trans (Nat.mul_le_mul_left _ largeProof.2.1)) _).trans b
  exact Edge.force (d:=431075) (r:=219) (t:=1000) prime_large s o l
    (by decide) (by decide) (by decide +kernel)

theorem top23 (s : Signs n u) (o : Vanishes n 1028812165447 u)
    (le : n ≤ 23*large) : 3953353 ∣ n := by
  have b : 23*hi largeBox+3953353 ≤ 733*3953353^260238 := by decide +kernel
  have l : n+3953353 ≤ 733*3953353^260238 :=
    (Nat.add_le_add_right (le.trans (Nat.mul_le_mul_left _ largeProof.2.1)) _).trans b
  exact Edge.force (d:=252329) (r:=128) (t:=1000) prime_large s o l
    (by decide) (by decide) (by decide +kernel)

theorem top2 (s : Signs n u) (o : Vanishes n 168779537 u)
    (le : n ≤ 2*small) : 42409 ∣ n := by
  have b : 2*hi smallBox+42409 ≤ 5*42409^3980 := by decide +kernel
  have l : n+42409 ≤ 5*42409^3980 :=
    (Nat.add_le_add_right (le.trans (Nat.mul_le_mul_left _ smallProof.2.1)) _).trans b
  exact Edge.force (d:=4303) (r:=203) (t:=1000) prime_small s o l
    (by decide) (by decide) (by decide +kernel)

theorem big_cap (le : n ≤ 23*large) : n < 2^5703034 :=
  (le.trans (Nat.mul_le_mul_left _ largeProof.2.1)).trans_lt
    (show 23*hi largeBox < 2^5703034 by decide +kernel)

theorem small_cap (le : n ≤ 2*small) : n < 2^61183 :=
  le.trans_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left small_binary.2 (by decide))

theorem compulsory_two (s : Signs n u) (o : Vanishes n 168779537 u)
    (le : n ≤ 2*small) : small ∣ n :=
  small_rest s o (small_cap le) (top2 s o le)

theorem compulsory_eleven (s : Signs n u) (o : Vanishes n 1028811986701 u)
    (le : n ≤ 11*large) : large ∣ n :=
  large_rest s o (big_cap (le.trans (Nat.mul_le_mul_right _ (by decide)))) (top11 s o le)

theorem compulsory_long (s : Signs n u) (o : Vanishes n 1028812165447 u)
    (le : n ≤ 23*large) : large ∣ n :=
  large_rest s (o.lower (by decide)) (big_cap le) (top23 s o le)

end Shortest
