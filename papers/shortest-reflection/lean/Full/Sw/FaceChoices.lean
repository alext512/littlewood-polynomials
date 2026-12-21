import Sw.SameValues

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {i j : ℕ} {a b : Bool} {z f : Word}

abbrev Choice31 := Bool × (Fin 29791 → Bool)
def variation (x : Choice31) : Word :=
  fun i => face x.1 (x.2 ⟨i%29791,by omega⟩) ((i/29791+20)%31)

def label (a : Bool) : ℤ := if a then 29 else 2

theorem variation_at (x : Choice31) (j : Fin 29791) (i : ℕ) :
    variation x (29791*i+j.val) = rot 20 (face x.1 (x.2 j)) i := by
  rw [variation,rot]
  have := j.isLt
  have v : (⟨(29791*i+j.val)%29791,by omega⟩:Fin 29791) = j := by ext; simp
  rw [v,show (29791*i+j.val)/29791 = i by omega]

theorem variation_piece (x : Choice31) (j : Fin 29791) :
    piece (variation x) j.val = rot 20 (face x.1 (x.2 j)) := by
  funext i
  exact variation_at x j i

theorem face_low (a b : Bool) : SmallRows 14 (face a b) := (face_valid a b).1.2

theorem variation_label (x : Choice31) (j : Fin 29791) :
    Shortest.digit 31 29791 (variation x) j 14 % 31 = label x.1 := by
  change Block14.moment 14 (piece (variation x) j) % 31 = _
  rw [variation_piece]
  exact Eq.trans (show Block14.moment 14 (rot 20 (face x.1 (x.2 j)))%31 =
    Block14.moment 14 (face x.1 (x.2 j))%31 from
    rotated (face_low x.1 (x.2 j)) (by decide) 20 (by decide) 14 le_rfl) (face_value ..)

theorem variation_input (x : Choice31) :
    Input 31 29791 14 29790 (variation x) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have e (i : ℕ) := variation_at x ⟨j,hj⟩ i
    simp_rw [e]
    rw [rot_sum]
    exact (face_valid ..).2
  · intro j hj
    have h := (face_low x.1 (x.2 ⟨j,hj⟩)).spin (by decide) 20 (by decide)
    rwa [← variation_piece] at h
  · intro t ht
    apply same_sums (fun i => Shortest.digit 31 29791 (variation x) i 14)
      (label x.1) _ (by decide) (a:=2) rfl ht
    intro j hj
    rw [show label x.1 % (↑(31:ℕ):ℤ) = label x.1 by cases x.1 <;> decide]
    exact variation_label x ⟨j,hj⟩

theorem varied (x : Choice31) : Design 3 14 29790 (variation x) := by
  refine ⟨by decide,by decide,by decide,by decide,variation_input x,?_,?_⟩
  · intro i hi
    have v := face_valid x.1 (x.2 ⟨i%29791,by omega⟩)
    have w : Wins (width 3) (cap 3) 14 0 (face x.1 (x.2 ⟨i%29791,by omega⟩)) :=
      ⟨⟨v.1.1,v.1.2,.inl rfl⟩,v.2⟩
    exact repeat_parity w (residue_product large_window 3) i hi
  intro i _
  exact ((face_valid x.1 (x.2 ⟨i%29791,by omega⟩)).1.1 ((i/29791+20)%31) (by omega)).1

end
end Shortest.Frequency
