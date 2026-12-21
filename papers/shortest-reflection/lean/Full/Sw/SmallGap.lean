import Sw.SmallJoin

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}
variable {M p scale fee : ℕ}

theorem separated_peak (z : Pulse s v r W M F) (w : 0 < W)
    (sep : s.padding r + W ≤ idx v*k) (hb : 0 < b) (i : ℕ) :
    (W:ℤ)*|((X^(idx v*k)-1)^b*z.Z).coeff i| ≤ z.cost*(idx v)*2^(b-1)*M := by
  let T := C (W:ℤ)*z.Z
  have g : Peak T (z.cost*(idx v)*M) := by
    intro j
    rw [show T = C (W:ℤ)*z.Z from rfl,coeff_C_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (W:ℤ))]
    exact z.flat j
  have l : T.natDegree < idx v*k :=
    natDegree_mul_le.trans_lt (by rw [natDegree_C,zero_add]; exact z.len.trans_le sep)
  have f : Peak ((X^(idx v*k)-1)*T) (z.cost*(idx v)*M) :=
    delayed_bound l (g:=fun _ => z.cost*(idx v)*M) (fun _ => rfl) g
  have u := z.positive
  have h := f.diff (by positivity) (idx v*k) (b-1) i
  rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel hb,
      show T = C (W:ℤ)*z.Z from rfl,mul_left_comm,coeff_C_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (W:ℤ))] at h
  exact h.trans (le_of_eq (by ring))

theorem pay_shift {t : ℕ} {C x : ℤ} (pos : 0 < W) (h : 0 ≤ C)
    (l : (W:ℤ)*x ≤ C*d*2^t*M) (e : scale*d*2^t*M ≤ W*k^b*p*fee) :
    (scale:ℤ)*x ≤ (k:ℤ)^b*C*p*fee := by
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < W from by exact_mod_cast pos)
  have f : (scale:ℤ)*d*2^t*M ≤ W*(k:ℤ)^b*p*fee := by exact_mod_cast e
  calc
    _ = scale*(W*x) := by ring
    _ ≤ scale*(C*d*2^t*M) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = C*(scale*d*2^t*M) := by ring
    _ ≤ C*(W*(k:ℤ)^b*p*fee) := mul_le_mul_of_nonneg_left f h
    _ = _ := by ring

theorem scaled_term (hv : v ∈ s.tests) (h : Represent v F M)
    (eq : s.count v = b+1) (r : ℕ)
    (hit : factor v ^ s.count v ∣ C (p:ℤ)*G - (X^(idx v)-1)^b*F)
    (pos : 0 < W) (pk : 0 < k) (pp : 0 < p)
    (size : b*(idx v*k)+(s.padding r + W) ≤ n)
    (sep : s.padding r + W ≤ idx v*k) (hb : 0 < b)
    (pay : scale*(idx v)*2^(b-1)*M ≤ W*k^b*p*fee) :
    Nonempty (Term s v r n scale fee G) := by
  obtain ⟨z⟩ := h.pulse hv r pos
  have hc := z.positive
  refine ⟨⟨_,(k:ℤ)^b*z.cost*p,by positivity,z.width k b size,?_,?_,?_,z.delay hv eq hit k⟩⟩
  · intro j
    exact pay_shift pos hc.le (separated_peak z pos sep hb j) pay
  · exact dvd_mul_of_dvd_right z.first _
  · intro w hw ne
    exact dvd_mul_of_dvd_right (z.others w hw ne) _

theorem shifted_wide (hv : v ∈ s.flex) (h : Wide s v r G F)
    (pos : 0 < W) (pk : 0 < k)
    (size : s.start v*(idx v*k)+(s.padding r + W) ≤ n)
    (sep : s.padding r + W ≤ idx v*k) (hb : 0 < s.start v)
    (pay : 2*scale*(idx v)*2^(s.start v-1)*2*v.1^s.bill r v ≤ W*k^s.start v*fee) :
    Nonempty (Term s v r n scale fee G) := by
  have mem := (mem_filter.mp hv).1
  have hp := (Frame.member.mp mem).1
  have g : ∀ i, |F.coeff i| ≤ ((2*v.1^(s.start v+s.bill r v):ℕ):ℤ) := by
    intro i; rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; exact h.peak i
  have l := Represent.padded hp (h.len.trans_le (Nat.totient_le _)) g
  apply scaled_term (p:=v.1^s.start v) mem l (Frame.full_step hv).symm r
      (by rw [Nat.cast_pow,map_pow]; exact h.hit) pos pk (pow_pos hp.pos _) size sep hb
  rw [pow_add]
  convert Nat.mul_le_mul_right (v.1^s.start v) pay using 1 <;> ring

end Little

end
end Shortest.Frequency
