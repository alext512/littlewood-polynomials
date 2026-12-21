import Sw.TrimReflection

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


theorem BoundedMoment.flip {P : ℤ[X]} (f : BoundedMoment P r A)
    (l : A.natDegree < n) (eq : C (2:ℤ)*F = A + flipAt (n-1) r A) :
    BoundedMoment P r F := by
  obtain ⟨Q,rfl,q,a⟩ := f
  let L : ℤ[X] := (X-1)^r
  have pm : L.Monic := (monic_X_sub_C (1:ℤ)).pow r
  have h : Q ≠ 0 := by intro z; rw [z,eval_zero] at q; exact (lt_irrefl _) q
  have g : (L*Q).natDegree ≤ n-1 := Nat.le_sub_one_of_lt l
  have w : Q.natDegree ≤ n-1-L.natDegree := by rw [natDegree_mul pm.ne_zero h] at g; omega
  rw [flipAt_prod g pm.ne_zero (flip_first r),←mul_add] at eq
  obtain ⟨Y,y⟩ := cancel_two pm ⟨_,eq⟩
  rw [y,mul_left_comm] at eq
  have e := congrArg (eval (1:ℤ)) (mul_left_cancel₀ pm.ne_zero eq)
  rw [eval_mul,eval_C,eval_add,eval_flip w] at e
  exact ⟨Y,y,by omega,by omega⟩

theorem projected_small (a : Trimmed s r n A w) (p : Paired n r A) (h : Even n) :
    ∃ B, C (2:ℤ)*B = A+flipAt (n-1) r A ∧ Trimmed s r n B (project n r w) ∧
        ∀ i < n, B.coeff (turn n i) = (-1)^r*B.coeff i := by
  obtain ⟨m,rfl⟩ := h
  have eq := p.identity a.len
  have l : (poly (m+m) (foldTarget m r A)).natDegree < m+m := poly_len (Nat.zero_lt_of_lt a.len)
  refine ⟨_,eq,⟨projected_odd p a.odd eq,l,a.moment.flip a.len eq,
    trimmed_project a.equal eq,?_⟩,fun _ e => projected_sym eq e⟩
  exact fun i => project_peak (a.flat i) (a.flat _) r

end Refinement

end
end Shortest.Frequency
