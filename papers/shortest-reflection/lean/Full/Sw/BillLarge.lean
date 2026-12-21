import Sw.BillSmall
import Sw.BillLast

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

open Little
variable {A : ℤ[X]} {I : Finset Tag}

theorem ex_large (s : Frame)
    (h : ∀ v : Tag, Nat.Prime v.1 → idx v ≤ s.U → v.1 ≠ 2 → s.cut v.2 < v.1 → v.1 ≠ s.P →
      denom*idx v*4*v.1^s.bill r v ≤ n*last v) :
    ∀ v ∈ exterior s, denom*idx v*4*v.1^s.bill r v ≤ n*last v := by
  intro v hv
  obtain ⟨_,e,p,d,u,o⟩ := exterior_data hv
  exact h v p d u o e

theorem ex_pass (s : Frame)
    (a : ∀ v ∈ s.fresh, ∃ Y, Wide s v r A Y) :
    ∀ v ∈ exterior s, ∃ Y, Wide s v r A Y :=
  fun v h => a v (exterior_data h).1

theorem paper_66 (a : budget31 (r+1) k)
    (len : 10000*frame31.Q*(2^k*scale31) ≤ 9986*n) (hn : large ≤ n)
    (z : ∀ v ∈ frame31.fresh, ∃ Y, Wide frame31 v r A Y)
    (l : A.natDegree < n)
    (g : ℕ → ℕ) (ge : ∀ i < 3, g i < idx (tag 31 i))
    (f : Tag → ℕ) (fe : ∀ v ∈ exterior frame31, f v < idx v) :
    (∑ i ∈ range 3, peak_cost A (tag 31 i) (31^(3-i)-1) n (g i)) +
      (∑ v ∈ exterior frame31, peak_cost A v 0 n (f v)) < 2/1000000 := by
  have t := last_total (exterior_card frame31)
  have high : r ≤ 1028812880431 := by rcases a with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have h : (∑ v ∈ exterior frame31, peak_cost A v 0 n (f v)) ≤ (740000000:ℝ)/denom := by
    exact exterior_sum (r:=r) frame31 l (by decide : 0 < denom)
      (ex_large (r:=r) frame31 (fun _ p d u o e => last_outer p d u o e high hn))
      (ex_pass (r:=r) (A:=A) frame31 z) f fe t
  apply lt_of_le_of_lt (add_le_add (sum_le_sum (g:=fun _ => (1:ℝ)/100000000)
    (fun i hi => (paper_65 a (mem_range.mp hi) len z l (ge i (mem_range.mp hi))).le)) h)
  norm_num [sum_const,denom]

end Price

end
end Shortest.Frequency
