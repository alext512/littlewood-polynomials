import Sw.TrimMeans
import Sw.SmallHigh

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

variable {m t' : ℤ}


def BoundedMoment (P : ℤ[X]) (r : ℕ) (A : ℤ[X]) : Prop :=
  ∃ Y : ℤ[X], A = (X-1)^r*Y ∧ 0 < Y.eval 1 ∧ Y.eval 1 ≤ 4*P.eval 1

theorem BoundedMoment.at_order (f : BoundedMoment P r A) :
    (X-1)^r ∣ A ∧ ¬(X-1)^(r+1) ∣ A := by
  obtain ⟨Y,e,b,_⟩ := f
  refine ⟨⟨Y,e⟩,fun dv => b.ne' ?_⟩
  rw [e,pow_succ] at dv
  have n0 : ((X:ℤ[X])-1)^r ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℤ))
  exact dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left n0).mp dv)

structure Trimmed (s : Frame) (r n : ℕ) (A : ℤ[X]) (w : Seq ℝ) : Prop where
  odd : Parity n A
  len : A.natDegree < n
  moment : BoundedMoment (basket s (r+1)) r A
  equal : AlignedWith (basket s (r+1)) (r+1) n w A
  flat : ∀ i, |w i| ≤ 931001/1000000

theorem trim_exact_means (a : Matched frame3 r n M R S)
    (b : (X-1)^(r+1) ∣ a.Z) (p : 0 < M) (q : 0 < d)
    (w : r*d+2*frame3.U^2 < n)
    (pay : M*8*(2^r*2^(r+1)) ≤ d^r*1) (fee : (↑(R+1:ℕ):ℝ)/M ≤ 931001/1000000) :
    ∃ B w, Trimmed frame3 r n B w ∧ C (4:ℤ) ∣ B - a.A := by
  let L := basket frame3 (r+1)
  have he : piece L r ∣ a.Z - C a.cost * a.A :=
    (mul_dvd_mul_left _ (basket_dvd frame3 _)).trans a.agrees
  obtain ⟨T,e⟩ := he
  have g : (X-1)^r ∣ a.A := (dvd_mul_right _ _).trans a.initial
  obtain ⟨t,le,hm⟩ := trim_exact g b e a.positive (basket_average frame3 _).1
  have l : r+2*frame3.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  have hp := basket_len frame3 (r+1)
  refine ⟨_,_,⟨climb_odd a.odd L r t,climb_len hp a.lenA l _,hm,
    remedy_identity hp e a.lenA a.lenZ w a.positive q t,?_⟩,
    climb_clear ..⟩
  intro i
  have pc := a.positive
  have z : (0:ℝ) < ↑(a.cost*(d:ℤ)^r) := by positivity
  apply le_trans _ fee
  rw [abs_div,abs_of_pos z,div_le_div_iff₀ z (by positivity),mul_comm _ (M:ℝ),
    mul_comm (↑(R+1:ℕ):ℝ)]
  exact_mod_cast remedy_flat le a.flat pc pay i

theorem matched_narrow (lo : 1 ≤ r) (hi : r ≤ H) :
    ∃ B w, Trimmed frame3 r small B w ∧ (Odd r → Paired small r B) := by
  obtain ⟨a,h,l⟩ := prepared hi
  have pay : denom*8*(2^r*2^(r+1)) ≤ (2^4096)^r*1 := by
    apply (Nat.mul_le_mul_right _ (by decide : denom*8 ≤ 2^53)).trans
    rw [←pow_add,←pow_add,←pow_mul,mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨B,w,t,e⟩ := trim_exact_means a l (by decide) (by positivity)
    (stride_space (hi.trans (by decide)) (by decide) (large_enough (by decide))) pay
    (by norm_num [narrowFee,denom])
  exact ⟨B,w,t,fun odd => (paired_lower h odd).change e⟩

end Refinement

end
end Shortest.Frequency
