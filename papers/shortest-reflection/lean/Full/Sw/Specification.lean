import Sw.Literal
import Sw.General
import Sw.Minima31
import Sw.Asym

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Reflection Sieve
namespace Actual
variable {r n k i : ℕ} {u f : Word} {a b : Bool} {σ : ℤ}

theorem smaller (lo : 168779537 ≤ r) (hi : r ≤ Little.H) :
    (∀ a, Least (hit r a false) small) ∧
    (∀ a, Least (hit r a true) (if Odd r then small else 2*small)) ∧
    Least (either r) small := by
  obtain ⟨x,y,z⟩ := Little.lengths_at lo hi
  exact ⟨(exacts ..).mpr x,(exacts ..).mpr y,(flexible ..).mpr z⟩

theorem larger (lo : 1028812373984 ≤ r) (hi : r ≤ 1028812403774) :
    (∀ a, Least (hit r a false) (3*large)) ∧
    (∀ a, Least (hit r a true) (4*large)) ∧ Least (either r) (4*large) := by
  obtain ⟨x,y,z,_⟩ := critical_minima lo hi
  exact ⟨(exacts ..).mpr x,(exacts ..).mpr y,(flexible ..).mpr z⟩

theorem ratio (lo : 1028812373984 ≤ r) (hi : r ≤ 1028812403774) :
    ∃ n m, 0 < n ∧ n < m ∧ 4*n=3*m ∧
      (∀ a, Least (hit r a false) n ∧ Least (hit r a true) m) ∧ Least (either r) m := by
  obtain ⟨x,y,z⟩ := larger lo hi
  exact ⟨3*large,4*large,Nat.mul_pos (by decide) large_window.positive,
    Nat.mul_lt_mul_of_pos_right (by decide) large_window.positive,
    Nat.mul_left_comm ..,fun a => ⟨x a,y a⟩,z⟩

theorem doubled (a : Bool) :
    (∀ r, ∃ n m, Least (hit r a false) n ∧ Least (hit r a true) m ∧
      n ≤ m ∧ m ≤ 2*n) ∧
    (∀ r, 168779537 ≤ r → r ≤ Little.H → Even r →
      Least (hit r a false) small ∧ Least (hit r a true) (2*small)) := by
  have e (r) (b) : hit r a b = Possible r a b := funext fun _ => propext criterion
  simp only [e]
  exact sharp_doubling a

theorem intervals :
    (Icc 168779537 Little.H).card = 2187 ∧
    ((Icc 168779537 Little.H).filter Even).card = 1093 ∧
    (Icc 1028812373984 1028812403774).card = 29791 ∧
    (Icc 1028811986701 1028812880430).card = 893730 ∧
    (∀ r ∈ Icc 1028811986701 1028812880430,
      ∃ s ρ, 0 < s ∧ s < 31 ∧ ρ < 29791 ∧ r=wide_order s ρ) ∧
    (∀ s t ρ τ, ρ < 29791 → τ < 29791 → wide_order s ρ = wide_order t τ → s=t ∧ ρ=τ) := by
  refine ⟨?_,Little.count_even,?_,?_,fun _ h => position_range.mp (mem_Icc.mp h),?_⟩
  · rw [Nat.card_Icc]; decide
  · rw [Nat.card_Icc]
  · rw [Nat.card_Icc]
  intro s t ρ τ h g
  unfold wide_order
  omega

end Actual

end
end Shortest.Frequency
