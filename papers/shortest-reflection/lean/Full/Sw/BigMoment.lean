import Sw.TrimStart
import Sw.LeanPrecision

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

theorem charged_moment (a : Matched s r n D R S) (extra : (X-1)^(r+1) ∣ a.Z) (h : Admitted s n r S)
    (p : 0 < D) (q : 0 < d) (w : r*d+2*s.U^2 < n)
    (pay : D*8*(2^r*2^(2*s.U^2)) ≤ d^r*b)
    (fee : (↑(R+b:ℕ):ℝ)/D ≤ 9995/10000) :
    ∃ B w, Ready s r n S B w ∧ BoundedMoment s.cycle r B ∧ C (4:ℤ) ∣ B - a.A ∧
      ∀ i, |w i| ≤ (↑(R+b:ℕ):ℝ)/D := by
  obtain ⟨T,e⟩ := a.agrees
  have g : (X-1)^r ∣ a.A := (dvd_mul_right _ _).trans a.initial
  obtain ⟨t,le,hY⟩ := trim_exact (P:=s.cycle) g extra e a.positive s.cycle_average.1
  have hb : BoundedMoment s.cycle r (vary s r a.A t) := hY
  obtain ⟨lo,hi⟩ := hb.at_order
  have l : r+2*s.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  have flat : ∀ i, |((adjust s r d a.Z T a.cost t).coeff i:ℝ) /
      ↑(a.cost*(d:ℤ)^r)| ≤ (↑(R+b:ℕ):ℝ)/D := by
    intro i
    have pc := a.positive
    have z : (0:ℝ) < ↑(a.cost*(d:ℤ)^r) := by positivity
    rw [abs_div,abs_of_pos z,div_le_div_iff₀ z (by positivity),mul_comm _ (D:ℝ),
      mul_comm (↑(R+b:ℕ):ℝ)]
    exact_mod_cast adjust_flat le a.flat pc pay i

  refine ⟨_,_,⟨a.odd.vary s r t,vary_len a.lenA l _,lo,hi,?_,
    tune_identity e a.lenA a.lenZ w a.positive q t,fun i => (flat i).trans fee⟩,
    hb,vary_clear ..,flat⟩
  rw [vary,←sub_sub]
  exact dvd_sub (a.full h) (dvd_mul_of_dvd_left (s.complete_dvd h.pos) _)

theorem charged31 (a : Matched frame31 r n denom ceiling S)
    (extra : (X-1)^(r+1) ∣ a.Z) (ok : Admitted frame31 n r S) (l : large ≤ n) (lo : 1028811986701 ≤ r)
    (hi : r ≤ 1028812880430) :
    ∃ B w, Ready frame31 r n S B w ∧ BoundedMoment frame31.cycle r B ∧ C (4:ℤ) ∣ B - a.A ∧
      ∀ i, |w i| ≤ 998941/1000000 := by
  have length := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 4140 ≤ 5703028)).trans (large_binary.trans l)
  have pay : denom*8*(2^r*2^(2*frame31.U^2)) ≤ (2^4096)^r*1 := by
    apply (Nat.mul_le_mul_right _ (by decide : denom*8 ≤ 2^53)).trans
    rw [←pow_add,←pow_add,←pow_mul,mul_one]
    exact Nat.pow_le_pow_right (by decide) (by rw [←Nat.add_assoc]; exact tuning31 _ lo)
  obtain ⟨B,w,t,c,h,p⟩ := charged_moment a extra ok (by decide) (by positivity)
    (stride_space (hi.trans (by decide)) (by decide) length) pay
    (by norm_num [ceiling,denom])
  exact ⟨B,w,t,c,h,fun i => (p i).trans (by norm_num [ceiling,denom])⟩

end Refinement

end
end Shortest.Frequency
