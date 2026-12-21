import Sw.Rate

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {p i j d k n r a b c m t β : ℕ} {s : Frame}

theorem scaled_cost (hp : 0 < p) (lower : 2^a ≤ p) (upper : p ≤ 2^b)
    (lf : 14+t+d*a ≤ (β+c*a)*t) (hf : 14+t+d*b ≤ (β+c*b)*t) :
    10000*2^t*p^d ≤ (2^β*p^c)^t := by
  have x : (a:ℝ) ≤ lg p := (lg_bin a).ge.trans (lg_le lower)
  have y : lg p ≤ (b:ℝ) := (lg_le upper).trans (lg_bin b).le
  have z : lg 10000 ≤ (14:ℝ) := by
    have q := (lg_le (by decide : 10000 ≤ 2^14)).trans (lg_bin _).le
    push_cast at q; exact q
  apply (lg_le_iff (by positivity) (by positivity)).mp
  rw [lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
    lg_bin,lg_pow,lg_pow,lg_mul (by positivity) (by positivity),lg_bin,lg_pow]
  by_cases e : (d:ℝ) ≤ c*(t:ℝ)
  · have l : (14:ℝ)+t+(d:ℝ)*a ≤ (β+(c:ℝ)*a)*t := by exact_mod_cast lf
    linarith only [z,l,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr x)]
  · have h : (14:ℝ)+t+(d:ℝ)*b ≤ (β+(c:ℝ)*b)*t := by exact_mod_cast hf
    linarith only [z,h,mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) (sub_nonneg.mpr y)]

theorem primary_can (hv : v ∈ s.flex) (e : v.1=s.P) (q : 0 < k)
    (f : s.Q*k+s.padding r ≤ n)
    (cost : 10000*2^s.count v*v.1^s.bill r v ≤ k^s.count v)
    (u : reserved ≤ b) : CanPay s v r n denom b := by
  have mem := (mem_filter.mp hv).1
  have mass : idx v*s.count v = s.Q := by
    rw [Frame.count,if_pos e,Nat.mul_div_cancel' (index_divides mem e)]
  refine ⟨idx v*k,k,Nat.mul_pos (idx_pos mem) q,q,?_,?_⟩
  · rw [←mass,← Frame.full_step hv] at f
    exact le_trans (by ring_nf; exact le_rfl) f
  rw [←Frame.full_step hv,pow_succ,pow_succ] at cost
  have g := Nat.mul_le_mul (Nat.mul_le_mul_left (idx v) cost) u
  rw [show denom = 10000*reserved from rfl]
  convert g using 1 <;> ring

def budget31 (r β : ℕ) :=
  (r ≤ 1028812403775 ∧ β=0) ∨ (r ≤ 1028812880431 ∧ β=2)

theorem table31 (j : ℕ) (hl : j < 3) (u : budget31 r β) (a : ℕ) (ha : a=4 ∨ a=5) :
    let t := 31^(3-j)
    14+t+(up r (31^j*30) + j*t)*a ≤ (β+1151147*a)*t := by
  rcases u with ⟨high,rfl⟩|⟨high,rfl⟩
  · have h : up r (31^j*30) ≤ up 1028812403775 (31^j*30) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right high _) _)
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) _)
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hj with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;> decide +kernel
  have h : up r (31^j*30) ≤ up 1028812880431 (31^j*30) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right high _) _)
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) _)
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;> decide +kernel

end
end Shortest.Frequency
