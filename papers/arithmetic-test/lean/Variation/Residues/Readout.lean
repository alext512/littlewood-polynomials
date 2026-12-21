import Residues.Lift
import Residues.Characters
import Residues.Bounds

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {J q : ℕ} {D R : Finset ℕ} {ms : List ℕ}
variable {g : ℕ → ℕ → ℝ} {z : K}

def evaluation (e : ℝ →+* K) (u : Seq ℝ) (z : K) :=
  ∑ i ∈ u.support, e (u i) * z^i

theorem retained_real (e : ℝ →+* K) (h : Ready J D ms) (sub : R ⊆ D)
    (cen : Centered R g) (hq : 0 < q) (hd : q ∣ J) (root : z^q = 1)
    (v l : Seq ℝ) (S : ℝ) :
    evaluation e (output J ms R g S v l) z = evaluation e v z := by
  have a := kept_phase h sub (lift_centered e cen) hq hd root
    (liftWord e v) (liftWord e l) (e S)
  rw [← lift_output,lift_score,lift_score] at a
  exact a

theorem removed_real (e : ℝ →+* K) (h : Ready J D ms) (sub : R ⊆ D)
    (cen : Centered R g) (hq : q ∈ D) (root : z^q = 1) (nontrivial : z ≠ 1)
    (v l : Seq ℝ) (S : ℝ) (N : ℕ) :
    evaluation e (output J ms R g S v l) z / N =
      if q ∈ R then e ((mass l / N) / S) * mean q (fun k => e (g q k) * z^k)
      else 0 := by
  have a := removed_phase h sub (lift_centered e cen) hq root nontrivial
    (liftWord e v) (liftWord e l) (e S) N
  rw [← lift_output,lift_score,lift_mass] at a
  simp only [map_div₀,map_natCast]
  exact a

/-- All samples are included. No post-convolution cutoff is applied.
This is the finite normalized identity with the original slack mass. -/
theorem restored (e : ℝ →+* K) (h : Ready J D ms) (sub : R ⊆ D)
    (cen : Centered R g) (hq : q ∈ R) (root : z^q = 1) (nontrivial : z ≠ 1)
    (v l : Seq ℝ) {S : ℝ} (N : ℕ) (avg : mass l / N = S) (hs : 0 < S) :
    evaluation e (output J ms R g S v l) z / N =
      mean q (fun k => e (g q k) * z^k) := by
  rw [removed_real e h sub cen (sub hq) root nontrivial,if_pos hq,avg,div_self hs.ne',
    map_one,one_mul]

end
end Residues
