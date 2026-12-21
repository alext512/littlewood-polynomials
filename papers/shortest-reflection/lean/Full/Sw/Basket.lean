import Sw.PlateStart
import Sw.SmallReduced
import Sw.KeepTerms

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

def limit (s : Frame) (k : ℕ) (v : Tag) :=
  min (s.count v) (k/(1000*(idx v).totient))

def basket (s : Frame) (k : ℕ) := s.mult (limit s k)

theorem basket_dvd (s : Frame) (k : ℕ) : basket s k ∣ s.cycle :=
  prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (min_le_left _ _)

theorem basket_average (s : Frame) (k : ℕ) : Average (basket s k) :=
  Average.prod fun _ hv => (factor_average (Frame.member.mp hv).1).pow _

theorem basket_len (s : Frame) (k : ℕ) : (basket s k).natDegree ≤ 2*s.U^2 := by
  have ne : s.cycle ≠ 0 := by
    intro e
    have := s.cycle_average.1
    rw [e,eval_zero] at this
    exact (lt_irrefl _) this
  exact (natDegree_le_of_dvd (basket_dvd s k) ne).trans s.cycle_degree

theorem count_each (h : v ∈ s.tests) (k : ℕ) : limit s k v ≤ (k/500)/idx v := by
  apply (min_le_right ..).trans
  rw [Nat.div_div_eq_div_mul]
  have z := phi_twice (Frame.member.mp h).1
  apply Nat.div_le_div_left _ (Nat.mul_pos (by decide : 0 < 500) (idx_pos h))
  omega

theorem sum_limit (s : Frame) (k : ℕ) :
    ∑ v ∈ s.tests, limit s k v ≤ (s.x+1)*(k/500) := by
  apply (sum_le_sum fun _ a => count_each a k).trans
  rw [← sum_image s.unique (f:=fun i => (k/500)/i)]
  have sub : s.tests.image idx ⊆ range (s.U+1) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ.mpr (Frame.member.mp hv).2.1)
  apply (sum_le_sum_of_subset sub).trans
  rw [sum_range_succ',Nat.div_zero,add_zero]
  exact octaves _ s.x

end Refinement

end
end Shortest.Frequency
