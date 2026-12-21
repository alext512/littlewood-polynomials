import Sw.TrimClimb

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

variable {m t' : ℤ}

theorem remedy_flat (l : |4*t'*m-T.eval 1| ≤ 8*m)
    (bnd : ∀ i, (M:ℤ)*|Z.coeff i| ≤ m*R)
    (hc : 0 < m) (u : M*8*(2^r*2^(r+1)) ≤ d^r*b) (i : ℕ) :
    (M:ℤ)*|(remedy (basket frame3 (r+1)) r d Z T m t').coeff i| ≤ (m*(d:ℤ)^r)*↑(R+b:ℕ) := by
  rw [remedy,coeff_add,coeff_C_mul,coeff_C_mul,Nat.cast_add]
  have x : (M:ℤ)*8*(2^r*2^(r+1)) ≤ (d:ℤ)^r*b := by exact_mod_cast u
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg M : (0:ℤ) ≤ M)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℤ)^r)]
  have g := mul_le_mul l (kept_peak r d i) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg M : (0:ℤ) ≤ M),
    mul_le_mul_of_nonneg_left (bnd i) (by positivity : (0:ℤ) ≤ (d:ℤ)^r),
    mul_le_mul_of_nonneg_left x hc.le]

def AlignedWith (P : ℤ[X]) (k n : ℕ) (w : Seq ℝ) (A : ℤ[X]) : Prop :=
  ∀ U : Seq ℝ, act (piece P k) U = 0 →
    ∑ i ∈ range n, (w i - (A.coeff i:ℝ))*U i = 0

theorem remedy_identity (hp : P.natDegree ≤ 2*s.U^2) (e : Z - C m*A = piece P r*T)
    (la : A.natDegree < n) (lz : Z.natDegree < n) (w : r*d+2*s.U^2 < n)
    (p : 0 < m) (q : 0 < d) (t' : ℤ) :
    let b := remedy P r d Z T m t'
    AlignedWith P (r+1) n (fun i => (b.coeff i:ℝ) / ↑(m*(d:ℤ)^r)) (climb P r A t') := by
  intro b U hu
  have l : r+2*s.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  have a := act_kill (remedy_cost d t' e) hu
  rw [act_sub,sub_eq_zero,act_mul] at a
  have z := congrFun a 0
  rw [act_C,act_range _ _ _ (remedy_length hp lz w),act_range _ _ _ (climb_len hp la l t')] at z
  simp only [zero_add] at z
  have pos : (0:ℝ) < ↑(m*(d:ℤ)^r) := by positivity
  simp_rw [sub_mul,div_mul_eq_mul_div]
  unfold b
  rw [sum_sub_distrib,←sum_div,z,mul_div_cancel_left₀ _ pos.ne',sub_self]

end Refinement

end
end Shortest.Frequency
