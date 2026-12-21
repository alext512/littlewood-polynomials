import Sw.FourSeed
import Sw.EvenBill
import Sw.TuneNumber

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

open Sieve
set_option exponentiation.threshold 6000000

theorem paired_ready31 {β M : ℕ} (h : large ≤ n) (a : budget31 r β)
    (w : 10000*frame31.Q*(2^β*scale31) ≤ 9986*n)
    (z : 10000*frame31.Q*M ≤ 9986*n) (lo : 1028811986701 ≤ r)
    (hi : r ≤ 1028812880430) (t : Admitted frame31 n r S)
    (e : SymCycle n r frame31.Q S) (y : Represent frame31.endTag S M) :
    ∃ B u, Ready frame31 r n S B u ∧ Paired n r B := by
  obtain ⟨f,p⟩ := (twin_invoice31 h a w z).matching y t e
  have l := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 4140 ≤ 5703028)).trans large_binary
  obtain ⟨B,u,c,d⟩ := f.ready t (hi.trans (by decide)) (by decide) (l.trans h) (tuning31 _ lo)
  exact ⟨B,u,c,p.change d⟩

theorem cost_five {n e : ℕ} (h : 134980*(923521*e) < 100000*n) :
    10000*923521*(5*e) ≤ 9986*(4*n) ∧ 10000*923521*(4*e) ≤ 9986*(4*n) := by omega

theorem four_symmetric (r : ℕ) :
    SymCycle (4*large) r frame31.Q (fourLead r) := by
  exact tiles_flip _ _ frame31.qpos (le_trans
    ((by decide : 923521 ≤ 2^20).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 20 ≤ 5703028))) (large_binary.trans (Nat.le_mul_of_pos_left _ (by decide))))
        (four_flip r (four_position large_window))

theorem four_ready (lo : 1028811986701 ≤ r) (hi : r ≤ 1028812403774) :
    ∃ B u, Ready frame31 r (4*large) (fourLead r) B u ∧ Paired (4*large) r B := by
  have t := cost_five large_size.1
  have y : Represent frame31.endTag (fourLead r) (5*scale31) :=
    scaled_represent frame31 (fourList r) 1151147 (four_input r).balance (fun i _ => four_bound r i)
  exact paired_ready31 (β:=2) (Nat.le_mul_of_pos_left _ (by decide))
    (Or.inr ⟨hi.trans (by decide),rfl⟩) t.2 t.1 lo (hi.trans (by decide))
    (four_admitted (by omega) hi) (four_symmetric r) y

end
end Shortest.Frequency
