import Sw.BasketSize
import Sw.LogLengths

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

theorem tenor (i : ℕ) :
    1/((i:ℝ)+2) ≤ log ((i:ℝ)+2) - log ((i:ℝ)+1) := by
  have a : 0 < (i:ℝ)+1 := by positivity
  have b : 0 < (i:ℝ)+2 := by positivity
  have h := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at h
  have g : ((i:ℝ)+1)/((i:ℝ)+2) - 1 = -(1/((i:ℝ)+2)) := by field_simp; ring
  linarith

theorem harmonic_total (n : ℕ) :
    ∑ i ∈ range n, 1/((i:ℝ)+2) ≤ log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,add_assoc,one_add_one_eq_two]
    linarith [tenor n]

theorem harmonic_tests (s : Frame) :
    ∑ v ∈ s.tests, 1/(idx v:ℝ) ≤ log s.U := by
  have h : Set.InjOn (fun v => idx v-2) ↑s.tests := by
    intro x hx y hy e
    apply s.unique hx hy
    have := idx_gt (Frame.member.mp hx).1
    have := idx_gt (Frame.member.mp hy).1
    dsimp at e
    omega
  have x : s.tests.image (fun v => idx v - 2) ⊆ range (s.U - 1) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have := idx_gt (Frame.member.mp hv).1
    have := (Frame.member.mp hv).2.1
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ s.tests.image (fun v => idx v-2), 1/((i:ℝ)+2) := by
      rw [sum_image h]
      refine sum_congr rfl fun v hv => ?_
      rw [Nat.cast_sub (show 2 ≤ idx v from idx_gt (Frame.member.mp hv).1),Nat.cast_ofNat,sub_add_cancel]
    _ ≤ _ := by
      have l := (sum_le_sum_of_subset_of_nonneg x
        (f:=fun i : ℕ => (1:ℝ)/((i:ℝ)+2)) (fun i _ _ => div_nonneg zero_le_one
          (add_nonneg (Nat.cast_nonneg i) (by norm_num)))).trans (harmonic_total _)
      rwa [Nat.cast_sub s.uPos,Nat.cast_one,sub_add_cancel] at l

end Refinement

end
end Shortest.Frequency
