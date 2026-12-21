import Sw.Prices
import Sw.Critical
import Sw.Three

/-! Kernel-certified size, residue and profile exclusions for the two full products. -/
namespace Shortest
open Sieve Reflection
set_option exponentiation.threshold 6000000
set_option maxRecDepth 2200
set_option maxHeartbeats 600000

def lo (b : Sieve.Box) := b.l * 2^b.e
def hi (b : Sieve.Box) := b.u * 2^b.e

theorem large_size :
    134980*(923521*scale31) < 100000*large ∧ 100000*large < 134981*(923521*scale31) := by
  have lw : 134980*(923521*scale31) < 100000*lo largeBox := by decide +kernel
  have up : 100000*hi largeBox < 134981*(923521*scale31) := by decide +kernel
  exact ⟨lt_of_lt_of_le lw (Nat.mul_le_mul_left _ largeProof.1),
         lt_of_le_of_lt (Nat.mul_le_mul_left _ largeProof.2.1) up⟩

theorem large_digits : 10^1716783 ≤ 3*large ∧ 3*large < 10^1716784 := by
  have lw : 10^1716783 ≤ 3*lo largeBox := by decide +kernel
  have up : 3*hi largeBox < 10^1716784 := by decide +kernel
  exact ⟨le_trans lw (Nat.mul_le_mul_left _ largeProof.1),
         lt_of_le_of_lt (Nat.mul_le_mul_left _ largeProof.2.1) up⟩

theorem large_window : Window large := by
  have pos : 0 < lo largeBox := by decide +kernel
  have lt : 100*hi largeBox ≤ 135*(923521*scale31) := by decide +kernel
  refine ⟨lt_of_lt_of_le pos largeProof.1,le_trans (Nat.mul_le_mul_left _ largeProof.2.1) lt,?_⟩
  rw [← Nat.mod_mod_of_dvd large (by decide : 1847042 ∣ modulus),largeProof.2.2]
  decide

theorem small_binary : 2^61181 < small ∧ small < 2^61182 := by
  have lw : 2^61181 < lo smallBox := by decide +kernel
  have up : hi smallBox < 2^61182 := by decide +kernel
  exact ⟨lt_of_lt_of_le lw smallProof.1,lt_of_le_of_lt smallProof.2.1 up⟩

theorem small_size : 167*(6561*3^38593) < 100*small ∧ 100*small < 168*(6561*3^38593) := by
  have lw : 167*(6561*3^38593) < 100*lo smallBox := by decide +kernel
  have up : 100*hi smallBox < 168*(6561*3^38593) := by decide +kernel
  exact ⟨lt_of_lt_of_le lw (Nat.mul_le_mul_left _ smallProof.1),
         lt_of_le_of_lt (Nat.mul_le_mul_left _ smallProof.2.1) up⟩

theorem small_layout : Layout small 2187 (3^38593) := by
  refine from_six (by decide) ?_ small_size.2
  rw [← Nat.mod_mod_of_dvd small (by decide : 6*2187 ∣ modulus),smallProof.2.2]
  decide

theorem small_exclusions (f : Word) (s : Signs small f) (h : Vanishes small 168779537 f) :
    ¬Palindrome small f ∧ ¬Vanishes small 168781724 f :=
  (at_three small_layout s h).2

theorem large_exclusions :
    (∀ f, Signs large f → ¬Vanishes large 1028812373984 f) ∧
    (∀ f, Signs (2*large) f → ¬Vanishes (2*large) 1028812373984 f) ∧
    (∀ f, Signs (3*large) f → Vanishes (3*large) 1028812373984 f → ¬EitherSign (3*large) f) :=
  ⟨fun _ => large_window.deny_B,fun _ => large_window.deny_double,
   fun _ => large_window.deny_reflection⟩

end Shortest
