import Sw.BillLimit
import Sw.DeltaExact

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

def peak_cost (A : ℤ[X]) (v : Tag) (b n i : ℕ) :=
  (idx v:ℝ)*4^b / (n:ℝ)^(b+1) * ‖atSite n A v b i‖

theorem primary_height (hv : v ∈ s.flex) (a : v.1=s.P) (r : ℕ) :
    height s v r = ceiling v.1 v.2 r (s.count v) := by
  have p := (Frame.flex_member s v hv).1
  rw [height,Frame.bill,if_pos a,idx,Nat.totient_prime_pow p (Nat.succ_pos _),
    Nat.succ_sub_one,Frame.start,if_pos (show s.Free v from (mem_filter.mp hv).2),ceiling]

theorem primary_cost {F A : ℤ[X]} (hv : v ∈ s.flex) (a : v.1=s.P)
    (h : Wide s v r A F) (l : A.natDegree < n)
    (z : k*expense v.1 v.2 r (s.count v) < n^s.count v)
    (pk : 0 < k) (hi : i < idx v) :
    peak_cost A v (s.start v) n i < 1/k := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt l
  have h₁ := paper_34_63 hv h l hi
  rw [primary_height hv a] at h₁
  rw [peak_cost,Frame.full_step hv]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by exact_mod_cast pk : (0:ℝ) < k),
    one_mul]
  have b : s.start v = s.count v-1 := by rw [Frame.start,if_pos (mem_filter.mp hv).2]
  rw [b,idx,Nat.cast_pow]
  unfold expense at z
  have f : (k:ℝ)*(4*(v.1:ℝ)^(v.2+1)*4^(s.count v-1)*((s.count v-1).factorial:ℝ)*
          (v.1:ℝ)^ceiling v.1 v.2 r (s.count v)) < (n:ℝ)^s.count v := by
    exact_mod_cast z
  convert f using 1
  ring

end Price

end
end Shortest.Frequency
