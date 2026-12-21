import Sw.SmallColor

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
structure Alone (s : Frame) (v : Tag) (r : ℕ) (Z : ℤ[X]) : Prop where
  first : (X-1)^r ∣ Z
  others : ∀ w ∈ s.tests, w ≠ v → factor w ^ s.count w ∣ Z

theorem Alone.mult (b : Alone s v r F) (G : ℤ[X]) : Alone s v r (G*F) :=
  ⟨dvd_mul_of_dvd_right b.first _,fun _ u ne => dvd_mul_of_dvd_right (b.others _ u ne) _⟩

theorem Alone.add (b : Alone s v r F) (c : Alone s v r G) : Alone s v r (F+G) :=
  ⟨dvd_add b.first c.first,fun _ u ne => dvd_add (b.others _ u ne) (c.others _ u ne)⟩

theorem alone_at (hi : i ≤ s.m) (w : Wraps (s.P^(i+1)) y) (z : ZeroSum s.P (s.P^i) y)
    (d : s.pad r (tag s.P i) ∣ G) :
    Alone s (tag s.P i) r (tint y G) := by
  obtain ⟨U,rfl⟩ := d
  exact ⟨Frame.pad_zero z _ _,fun _ hw ne => Frame.pad_other (s.primary_member hi) hw ne w z U⟩

theorem pad_at (hi : i ≤ s.m) (r : ℕ) :
    Average (s.pad r (tag s.P i)) ∧ (s.pad r (tag s.P i)).natDegree ≤ s.padding r := by
  refine ⟨Frame.pad_average (s.primary_member hi) r,?_⟩
  have t := Frame.pad_size (s.primary_member hi) r
  have ne : layer (idx (tag s.P i)) 1 ≠ 0 := by
    intro e
    have d := congrArg (Polynomial.eval (1:ℤ)) e
    rw [layer_eval,eval_zero] at d
    exact (idx_pos (s.primary_member hi)).ne' (by exact_mod_cast d)
  by_cases h : s.pad r (tag s.P i) = 0
  · rw [h,natDegree_zero]; exact Nat.zero_le _
  rw [natDegree_mul ne h] at t
  exact le_trans (Nat.le_add_left _ _) t

abbrev jetTag := tag frame3.P 6
def pads := frame3.pad H jetTag * frame3.pad H frame3.endTag
def wave (W : ℕ) := layer q 1 * (pads * layer W 1)
def mass (W : ℕ) := pads.eval 1 * (W:ℤ)
def trim := 2*frame3.padding H + q

theorem pads_data : Average pads ∧ pads.natDegree ≤ 2*frame3.padding H := by
  have a := pad_at (s:=frame3) (by decide : 6 ≤ frame3.m) H
  have b := pad_at (s:=frame3) (le_refl frame3.m) H
  exact ⟨a.1.mul b.1,natDegree_mul_le.trans (by rw [two_mul]; exact Nat.add_le_add a.2 b.2)⟩

theorem mass_pos (p : 0 < W) : 0 < mass W :=
  mul_pos pads_data.1.1 (by exact_mod_cast p)

theorem wave_size (p : 0 < W) : (wave W).natDegree < trim + W := by
  have t := (layer_width (by decide : 0 < q)).le
  have a := natDegree_mul_le.trans (Nat.add_le_add t pads_data.2)
  rw [wave,←mul_assoc,trim,add_comm _ q]
  exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt a (layer_width p))

theorem wave_peak (W i : ℕ) :
    |(wave W).coeff i| ≤ (q:ℤ)*pads.eval 1 := by
  have a := (Average.layer (by decide : 0 < q) 1).mul pads_data.1
  have h := a.2 _ _ zero_le_one (Shortest.Frequency.flat W) i
  rw [mul_assoc,eval_mul,layer_eval,mul_one] at h
  exact h

theorem wave_main (W : ℕ) : frame3.pad H frame3.endTag ∣ wave W :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ (frame3.pad H jetTag)) _) _

theorem wave_jet (W : ℕ) : frame3.pad H jetTag ∣ wave W :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ (frame3.pad H frame3.endTag)) _) _

theorem primary_alone (W : ℕ) : Alone frame3 frame3.endTag H (tint principal (wave W)) :=
  alone_at (le_refl frame3.m) primary_per primary_sum (wave_main W)

theorem bias_alone (W : ℕ) (h : Wraps m y) :
    Alone frame3 frame3.endTag H (tint (bias y) (wave W)) :=
  alone_at (le_refl frame3.m) (bias_per h) (bias_sum h) (wave_main W)

theorem stripe_alone (W : ℕ) (h : Bounded F y) :
    Alone frame3 jetTag H (tint y (wave W)) :=
  alone_at (by decide : 6 ≤ frame3.m) h.period h.balance (wave_jet W)

end Little

end
end Shortest.Frequency
