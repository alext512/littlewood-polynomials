import Sw.LogFixed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option exponentiation.threshold 6000000

theorem small_position : small % (6*2187) = 2*2187 := by
  rw [← Nat.mod_mod_of_dvd small (by decide : 6*2187 ∣ modulus),smallProof.2.2]
  decide

theorem large_position : large / 29791 % 62 = 14 := by
  suffices ∀ x : ℕ, x % 1847042 = 29791*14 → x / 29791 % 62 = 14 from
    this large large_window.position
  intro x h
  omega

theorem manuscript_endpoints :
    494101926189089721693406427186447636906353500*2^5702880 < large ∧
    large < 494101926189089721693406427186447661266799750*2^5702880 :=
  ⟨lt_of_lt_of_le (by decide +kernel) largeProof.1,lt_of_le_of_lt largeProof.2.1
    (by decide +kernel)⟩

theorem paper_49 :
    2^40/2 < (1028811986701:ℕ) ∧ (1028811986701:ℕ) < 1028812880430 ∧
    (1028812880430:ℕ) < 2^40 ∧ 3953013 < price 1028811986701 3 31 ∧
    price 1028811986701 3 31 < price 1028812880431 3 31 ∧
    price 1028812880431 3 31 < 3953018 := by
  refine ⟨by decide,by decide,by decide,?_,shift 3 (by norm_num) (by norm_num),?_⟩
  · simpa only [Nat.cast_ofNat] using floor 31 3 1028811986701 3953013 4
      (by decide) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using ceil 31 3 1028812880431 3953018 4
    (by decide) (by decide +kernel)

end LogTest

end
end Shortest.Frequency
