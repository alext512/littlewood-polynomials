import Sw.SmallShare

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
theorem Alone.slide (w : Alone s s.endTag r F) (dv : s.Q ∣ b) (v : Tag) :
    Alone s v r (pulse b F) := by
  refine ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_right w.first _) _,?_⟩
  intro t ht _
  by_cases e : t=s.endTag
  · subst t
    rw [s.end_count,pow_one]
    obtain ⟨k,rfl⟩ := dv
    have d : phi s.Q ∣ (X^(s.Q*k)-1) := by
      rw [mul_comm s.Q,←layer_identity]
      exact dvd_mul_of_dvd_left (cyclotomic.dvd_X_pow_sub_one s.Q ℤ) _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (w.others t ht e) _) _

theorem pulse_alone (u : Bounded F y) (dv : q ∣ b) (W : ℕ) :
    Alone frame3 jetTag H (pulse b (C C₀*tint (share y) (wave W))) := by
  rw [share_eq,mul_add,show ∀ Z T : ℤ[X], pulse b (Z+T)=pulse b Z+pulse b T by
    intro Z T; simp only [pulse,mul_add]]
  exact (((((stripe_alone W u).mult (C 5)).mult (C C₀)).mult
    (X^b-1)).mult (X^(2*b)-1)).add (((bias_alone W u.period).mult (C C₀)).slide dv _)

theorem delay_length (h : F.natDegree < b) : ((X^b-1)*F).natDegree < 2*b := by
  apply natDegree_mul_le.trans_lt
  rw [show ((X:ℤ[X])^b-1).natDegree=b by simpa using natDegree_X_pow_sub_C (n:=b) (r:=(1:ℤ))]
  omega

theorem delayed_bound (u : F.natDegree < b) {g : ℕ → ℤ}
    (d : ∀ i, g (i+b) = g i) (h : ∀ i, |F.coeff i| ≤ g i) :
    ∀ i, |((X^b-1)*F).coeff i| ≤ g i := by
  intro i
  rw [sub_mul,one_mul,coeff_sub,coeff_X_pow_mul']
  split
  next a =>
    rw [coeff_eq_zero_of_natDegree_lt (u.trans_le a),sub_zero,←Nat.sub_add_cancel a,d,
      Nat.add_sub_cancel]
    exact h _
  next => rw [zero_sub,abs_neg]; exact h i

theorem delayed_twice (u : F.natDegree < b) {g : ℕ → ℤ}
    (d : ∀ i, g (i+b) = g i) (h : ∀ i, |F.coeff i| ≤ g i) :
    (pulse b F).natDegree < 4*b ∧ ∀ i, |(pulse b F).coeff i| ≤ g i := by
  have t := delay_length u
  exact ⟨by rw [show 4*b=2*(2*b) by omega]; exact delay_length t,
    delayed_bound t (fun i => by rw [two_mul,←add_assoc,d,d]) (delayed_bound u d h)⟩

theorem height (h : Bounded F y) (W : ℕ) (i : ℕ) :
    |(C C₀*tint (share y) (wave W)).coeff i| ≤ C₀*((cold i:ℤ)*18)*(q*pads.eval 1) := by
  have a : 0 < C₀ := pow_pos (by decide) _
  rw [coeff_C_mul,tint_coeff,abs_mul,abs_mul,abs_of_pos a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (share_bound h i)
    (wave_peak W i) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by decide : (0:ℤ) ≤ 18))) a.le

theorem wave_width (a : ℤ) (y : Word) (p : 0 < W) :
    (C a*tint y (wave W)).natDegree < trim + W := by
  refine natDegree_mul_le.trans_lt ?_
  rw [natDegree_C,zero_add]
  exact (tint_len _ _).trans_lt (wave_size p)

end Little

end
end Shortest.Frequency
