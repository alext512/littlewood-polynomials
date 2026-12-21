import Sw.LogOutside
import Sw.SmallNear
import Sw.OutsidePay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

open Sieve
set_option exponentiation.threshold 6000000
set_option maxRecDepth 3500

theorem prime_three (hp : Nat.Prime p) (dv : ¬ p ∣ small) :
    price (168781724:ℕ) 0 p < ((42400:ℕ):ℝ) ∧
    (42473 ≤ p → price (168781724:ℕ) 0 p < ((42350:ℕ):ℝ)) := by
  have two := hp.two_le
  have odd : 2 < p := by
    rcases two.eq_or_lt with l|l
    · subst p
      exact (dv (by simpa using (small_two (j:=1)).mpr (by decide))).elim
    exact l
  have g : 42409 < p := lt_of_not_ge (fun f => dv
    (by simpa using (small_cut hp odd (j:=0)).mpr f))
  have a : 42433 ≤ p := by
    by_cases h : p < 42473
    · have := Little.near_choices g h hp
      omega
    omega
  exact ⟨external 42433 0 168781724 42400 15 (by decide) a le_rfl (by decide +kernel),
    fun h => external 42473 0 168781724 42350 15 (by decide) h le_rfl (by decide +kernel)⟩

theorem prime_thirty_one (hp : Nat.Prime p) (dv : ¬ p ∣ large) :
    price (1028812880431:ℕ) 0 p < ((3953000:ℕ):ℝ) ∧
    (p ≠ 3953393 → price (1028812880431:ℕ) 0 p < ((3952959:ℕ):ℝ)) := by
  have two := hp.two_le
  have odd : 2 < p := by
    rcases two.eq_or_lt with l|l
    · subst p
      exact (dv (by simpa using (large_two (j:=1)).mpr (by decide))).elim
    exact l
  have g : 3953353 < p := lt_of_not_ge (fun f => dv
    (by simpa using (large_cut hp odd (j:=0)).mpr f))
  have a := missing31 hp g
  exact ⟨external 3953393 0 1028812880431 3953000 21 (by decide) (by omega) le_rfl
      (by decide +kernel),
    fun h => external 3953437 0 1028812880431 3952959 21 (by decide) (by omega) le_rfl
      (by decide +kernel)⟩

theorem paper_12 :
    1000*(∑ p ∈ (Ioo 42409 42473).filter Nat.Prime, p*p^up 168781723 (p-1)) < small := by
  let I : Finset ℕ := {42433,42437,42443,42451,42457,42461,42463,42467}
  have sub : (Ioo 42409 42473).filter Nat.Prime ⊆ I := by
    intro p hp
    obtain ⟨f,g⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioo.mp f
    simpa only [I,mem_insert,mem_singleton] using Little.near_choices l u g
  have m : 1000*(∑ p ∈ I, p*p^up 168781723 (p-1)) < lo smallBox := by
    unfold I
    decide +kernel
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))
    (m.trans_le smallProof.1)

theorem paper_51 :
    1000000*(4*3953393^(1+up 1028812880430 (3953393-1))) < large :=
  lt_of_lt_of_le (by decide +kernel) largeProof.1

end LogTest

end
end Shortest.Frequency
