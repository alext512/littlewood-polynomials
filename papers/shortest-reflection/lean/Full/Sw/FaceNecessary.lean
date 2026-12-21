import Sw.FaceChoices

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {i j : ℕ} {a b : Bool} {z f : Word}

theorem read_top (sg : Signs (3*large) f) (o : Vanishes (3*large) 1028812403774 f) :
    ∃ z, Design 3 14 29790 z ∧ Writes (3*large) f z := by
  have cap := large_window.caps.2.2
  obtain ⟨z,h⟩ := thirty_one (s:=14) (ρ:=29790) (by decide) (by decide) (by decide)
    (under_cap cap (by decide)) sg o
  have values (x : ℕ) (hx : x < 923521) :
      |z x| ≤ 4 ∧ z x % 2 = (Rays.size (3*large) 923521 x:ℤ)%2 := by
    have j : x%29791 < 29791 := by omega
    have i : x/29791 < 31 := by omega
    have y := piece_cap h sg (D:=scale31) rfl cap (triple_position large_window) j i
    rw [←site_parity (triple_position large_window) j i, piece,address,Nat.div_add_mod] at y
    exact y
  refine ⟨z,⟨by decide,by decide,by decide,by decide,
    ⟨h.balance,h.low,h.final⟩,fun i hi => (values i hi).2,fun i hi => (values i hi).1⟩,?_⟩
  exact fun i _ => Profile.site _ _ h i

theorem single_row (d : Design 3 14 29790 z) (hj : j < 29791) :
    ∃ a b, (∀ i < 31, z (29791*i+j) = rot 20 (face a b) i) ∧
      Shortest.digit 31 29791 z j 14 % 31 = label a := by
  obtain ⟨a,b,e⟩ := g3complete (d.row hj)
  have he (i : ℕ) (hi : i < 31) : z (29791*i+j) = rot 20 (face a b) i := by
    have u := e ((i+20)%31) (by omega)
    change rot 11 (piece z j) ((i+20)%31) = _ at u
    rw [rot,show ((i+20)%31+11)%31 = i by omega] at u
    exact u
  refine ⟨a,b,he,?_⟩
  have t := (show Block14.moment 14 (rot 20 (face a b))%31 =
    Block14.moment 14 (face a b)%31 from
    rotated (face_low a b) (by decide) 20 (by decide) 14 le_rfl).trans (face_value ..)
  rw [Shortest.digit,sum_congr rfl fun i h => congrArg ((i.choose 14:ℤ)*·)
    (he i (mem_range.mp h))]
  exact t

theorem common_sign (d : Design 3 14 29790 z) :
    ∃ x : Choice31, ∀ i < 923521, z i = variation x i := by
  have blocks (j : Fin 29791) := single_row d j.isLt
  choose a b e u using blocks
  let c := (⟨29790,by decide⟩ : Fin 29791)
  have constant (j : Fin 29791) : a j = a c := by
    have g := common_label (v:=fun i => Shortest.digit 31 29791 z i 14)
      (by decide : Nat.Prime 31) (m:=29791) (a:=2) rfl d.tests.final j.isLt
    have l : label (a j) = label (a c) := (u j).symm.trans (g.trans (u c))
    cases h : a j <;> cases k : a c <;> rw [h,k] at l <;> simp [label] at l ⊢
  refine ⟨(a c,b),?_⟩
  intro i hi
  let j : Fin 29791 := ⟨i%29791,by omega⟩
  have v := e j (i/29791) (by omega)
  rw [constant] at v
  have eq : 29791*(i/29791)+j.val=i := Nat.div_add_mod i 29791
  rw [eq] at v
  exact v

end
end Shortest.Frequency
