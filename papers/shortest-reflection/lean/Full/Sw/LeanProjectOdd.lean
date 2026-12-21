import Sw.LeanProject

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

theorem projected_odd (p : Paired n r A) (a : Parity n A)
    (e : C (2:ℤ)*F = A + flipAt (n-1) r A) : Parity n F := by
  obtain ⟨U,h⟩ := p
  have b : C (2:ℤ)*(A-F) = C 2*(C 2*U) := by
    rw [mul_sub,e,←mul_assoc (C (2:ℤ)) (C 2),←map_mul,
      show (2:ℤ)*2=4 by decide,←h]
    norm_num
    ring
  have k : C (2:ℤ) ∣ A-F :=
    ⟨U,mul_left_cancel₀ (C_ne_zero.mpr (by decide : (2:ℤ) ≠ 0)) b⟩
  unfold Parity
  convert dvd_sub a k using 1
  ring

theorem projected_sym (e : C (2:ℤ)*F = A + flipAt (n-1) r A) (hi : i < n) :
    F.coeff (turn n i) = (-1)^r * F.coeff i := by
  have x := flip_read e hi
  have y := flip_read e (turn_lt hi)
  rw [turn_turn hi] at y
  rcases sign_cases r with g|g <;> rw [g] at x y ⊢ <;> omega

theorem projected (a : Ready s r n S A w) (sy : SymCycle n r s.Q S)
    (p : Paired n r A) (h : Even n) :
    ∃ B, C (2:ℤ)*B = A+flipAt (n-1) r A ∧ Ready s r n S B (project n r w) ∧
        ∀ i < n, B.coeff (turn n i) = (-1)^r*B.coeff i := by
  obtain ⟨m,rfl⟩ := h
  have eq := p.identity a.len
  obtain ⟨lo,hi⟩ := flip_order a.len a.zeros a.sharp eq
  have l : (poly (m+m) (foldTarget m r A)).natDegree < m+m := poly_len (Nat.zero_lt_of_lt a.len)
  refine ⟨_,eq,⟨projected_odd p a.odd eq,l,lo,hi,
    sy.mean s.qpos a.len a.cycle eq,project_aligned a.equal eq,?_⟩,fun _ e => projected_sym eq e⟩
  exact fun i => project_peak (a.flat i) (a.flat _) r

end Refinement

end
end Shortest.Frequency
