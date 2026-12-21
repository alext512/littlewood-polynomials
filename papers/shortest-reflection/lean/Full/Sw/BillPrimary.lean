import Sw.BillTables

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

open Little
variable {A : ℤ[X]}

theorem first_bill (g : i < s.m) (l : A.natDegree < n)
    (u : ∃ F, Wide s (tag s.P i) r A F)
    (t : k * expense s.P i r (s.P^(s.m-i)) < n^(s.P^(s.m-i)))
    (pk : 0 < k) (hj : j < idx (tag s.P i)) :
    peak_cost A (tag s.P i) (s.P^(s.m-i)-1) n j < 1 / (k:ℝ) := by
  obtain ⟨F,u⟩ := u
  have v : tag s.P i ∈ s.flex := is_primary g.le
  rw [←s.first_count g.le] at t ⊢
  have e := primary_cost v rfl u l t pk hj
  rwa [Frame.start,if_pos (mem_filter.mp v).2] at e

theorem independent (hi : i < 6) (g : i < s.m)
    (a : ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v r A Y) :
    ∃ Y, Wide s (tag s.P i) r A Y := by
  apply a
  refine mem_erase.mpr ⟨?_,before_last g⟩
  intro z; exact hi.ne (congrArg Prod.snd z)

theorem inner (g : i < s.m)
    (a : ∀ v ∈ s.fresh, ∃ Y, Wide s v r A Y) :
    ∃ Y, Wide s (tag s.P i) r A Y := a _ (before_last g)

theorem first_bill_at (hs : s.P=p) (hm : s.m=m) (g : i < m)
    (l : A.natDegree < n)
    (u : ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v r A Y)
    (t : k * expense p i r (p^(m-i)) < n^(p^(m-i)))
    (pk : 0 < k) (hj : j < idx (tag p i)) (hi : i < 6) :
    peak_cost A (tag p i) (p^(m-i)-1) n j < 1 / (k:ℝ) := by
  subst p m
  exact first_bill g l (independent hi g u) t pk hj

theorem third_power (a : Rounded small A) (hi : i < 6)
    (hj : j < idx (tag 3 i)) :
    peak_cost A (tag 3 i) (3^(7-i)-1) small j < 1 / (allowance i:ℝ) := by
  exact first_bill_at (s:=frame3) (n:=small) (r:=H) (p:=3) (m:=7) (i:=i)
    rfl rfl (by omega) a.left.len a.done (small_table hi)
    (by unfold allowance; split <;> decide) hj hi

theorem paper_41 (a : Rounded small A) (f : ℕ → ℕ)
    (fe : ∀ i < 6, f i < idx (tag 3 i)) :
    ∑ i ∈ range 6, peak_cost A (tag 3 i) (3^(7-i)-1) small (f i) < 4/1000 := by
  apply lt_of_le_of_lt (sum_le_sum (g:=fun i => 1/(allowance i:ℝ))
    (fun i hi => (third_power a (mem_range.mp hi) (fe _ (mem_range.mp hi))).le))
  norm_num [allowance,sum_range_succ]

theorem paper_65 (a : budget31 (r+1) k) (h : i < 3)
    (len : 10000*frame31.Q*(2^k*scale31) ≤ 9986*n)
    (z : ∀ v ∈ frame31.fresh, ∃ Y, Wide frame31 v r A Y)
    (l : A.natDegree < n) (hj : j < idx (tag 31 i)) :
    peak_cost A (tag 31 i) (31^(3-i)-1) n j < 1/100000000 := by
  have g : i < frame31.m := h
  have e := first_bill g l (inner (s:=frame31) (r:=r) g z) (high_table a h len) (by decide) hj
  rw [Nat.cast_ofNat] at e
  exact e

end Price

end
end Shortest.Frequency
