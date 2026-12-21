import Sw.SmallMatched
import Sw.Mirrored
import Sw.ReadyWord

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

open Reflection

theorem at_lower {S : ℤ[X]} (a : Matched s k n denom maxFee S) (h : r ≤ k) :
    ∃ b : Matched s r n denom maxFee S, b.A=a.A := by
  refine ⟨⟨a.A,a.Z,a.cost,a.positive,a.odd,a.lenA,a.lenZ,?_,a.prescribed,?_,a.flat⟩,rfl⟩
  · exact (mul_dvd_mul_right (pow_dvd_pow _ h) _).trans a.initial
  exact (mul_dvd_mul_right (pow_dvd_pow _ h) _).trans a.agrees

theorem paired_lower (p : Paired n H A) (hr : Odd r) : Paired n r A := by
  unfold Paired flipAt at *
  simpa only [hr.neg_one_pow,(by decide : Odd H).neg_one_pow] using p

theorem flip_lower (hr : Odd r) : SymCycle small r frame3.Q main := by
  have p := flipped enough classes
  unfold SymCycle flipAt at *
  simpa only [hr.neg_one_pow,(by decide : Odd H).neg_one_pow] using p

theorem even_size : Even small := by
  have f := classes
  rw [Nat.even_iff]
  omega

theorem high_ready (lo : 33600000 ≤ r) (hi : r ≤ H) :
    ∃ B w, Ready frame3 r small main B w ∧ (Odd r → Paired small r B) := by
  obtain ⟨a,p⟩ := matched
  obtain ⟨c,e⟩ := at_lower a hi
  obtain ⟨B,w,t,h⟩ := c.ready (admitted (by omega) hi) (hi.trans (by decide)) (by decide)
    (large_enough (by decide)) (tuning3 _ lo)
  exact ⟨B,w,t,fun odd => (paired_lower (e.symm ▸ p) odd).change h⟩

theorem supply {w : Symmetry.Seq ℝ} (a : Ready frame3 r small main B w)
    (p : Odd r → Paired small r B) (lo : 11400 ≤ r) (hi : r ≤ H) :
    Supplied small r := by
  have u := small_survey (k:=r+1) (by omega) (by unfold H at hi; omega) size
  by_cases e : Odd r
  · obtain ⟨f,s,o,_,h⟩ := a.reflects even_size (flip_lower e) (p e) u (by decide)
    exact ⟨_,s,o,fun _ => (prescribed_odd e).mp h⟩
  obtain ⟨f,s,o,_⟩ := a.exists_word u (by decide)
  exact ⟨_,s,o,fun g => (e g).elim⟩

theorem high_supply (lo : 33600000 ≤ r) (hi : r ≤ H) : Supplied small r := by
  obtain ⟨_,_,a,p⟩ := high_ready lo hi
  exact supply a p (by omega) hi

theorem high_minima :
    (∀ r, 168779537 ≤ r → r ≤ H → Reflection.Four small r) ∧ Reflection.Maximum small H :=
  conditional_small (fun _ lo hi => high_supply (by omega) hi)

end Little

end
end Shortest.Frequency
