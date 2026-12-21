import Sw.Peak
import Sw.Ratings

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ j : ℕ} {σ : ℤ} {z : Word}

theorem residue_shape (h : ℕ) :
    Grid31.residue h < 62 ∧ width h ≤ 30 ∧ width h + 2 * offset h = Grid31.residue h ∧ offset h ≤ 30 := by
  unfold width offset Grid31.residue
  omega

theorem turn_parity (h : ℕ) (hi : i < 31) :
    raw (Grid31.residue h) ((i+offset h)%31) = if i < width h then 1 else 0 := by
  have p := residue_shape h
  unfold raw offset width
  split_ifs <;> omega

theorem back_parity (h : ℕ) (hi : i < 31) :
    (if (i+(31-offset h))%31 < width h then (1:ℤ) else 0) = raw (Grid31.residue h) i := by
  have p := residue_shape h
  have e := turn_parity h (i:=(i+(31-offset h))%31) (by omega)
  rw [show (((i+(31-offset h))%31+offset h)%31) = i by omega] at e
  exact e.symm

theorem residue_product {B : ℕ} (a : Window B) (h : ℕ) :
    (h*B)%1847042 = 29791*Grid31.residue h := by
  rw [← Nat.mul_mod_mod,a.position, mul_left_comm, Grid31.residue]
  omega

theorem flip_piece (hd : 923521 ≤ n) (p : n%1847042 = 29791*Grid31.residue h)
    (hi : i < 923521) :
    ((n-1-i)%923521/29791 + (31-offset h))%31 =
      Block14.mate (width h) ((i/29791+(31-offset h))%31) := by
  have a := residue_shape h
  unfold Block14.mate
  omega

theorem center_pair (p : n%1847042 = 29791*Grid31.residue h) (hi : i < 31) :
    n ≡ address 14895 ((Block14.mate (width h) i + offset h)%31) +
      address 14895 ((i+offset h)%31) + 1 [MOD 923521] := by
  have a := residue_shape h
  unfold Nat.ModEq address Block14.mate
  omega

theorem opposite_rows {u : Word} (p : n%1847042 = 29791*Grid31.residue h)
    (a : Profile 31 29791 1151147 s ρ (poly n u) z) (v : Signed n σ u) :
    Block14.Reflects (width h) σ (rot (offset h) (piece z 14895)) := by
  intro i hi
  have he := v.weights
    (address_lt (by decide : 14895 < 29791) (by omega : (i+offset h)%31 < 31))
    (address_lt (by decide : 14895 < 29791)
      (by omega : (Block14.mate (width h) i+offset h)%31 < 31)) (center_pair p hi)
  have ex (i : ℕ) : Reflection.weight n 923521 u i = (31:ℤ)^1151147 * z i :=
    Profile.site _ _ a i
  rw [ex,ex,mul_left_comm σ] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (31:ℤ) ≠ 0)) he

def repeat31 (h : ℕ) (z : Word) : Word :=
  tiles 29791 (rot (31-offset h) z)

theorem repeat_bound (hz : Wins (width h) (cap h) s σ z) (i : ℕ) :
    |repeat31 h z i| ≤ (cap h:ℤ) :=
  (hz.1.pos ((i/29791+(31-offset h))%31) (by omega)).1

theorem repeat_input (hz : Wins (width h) (cap h) s σ z) (st : s < 31) (l : ρ < 29791) :
    Input 31 29791 s ρ (repeat31 h z) := by
  apply uniform_input (by decide) (a:=2) rfl l
  · rw [rot_sum]
    exact hz.2
  exact SmallRows.spin hz.1.low st _ (by omega)

theorem repeat_parity (hz : Wins (width h) (cap h) s σ z)
    (p : n%1847042 = 29791*Grid31.residue h) :
    ∀ i < 923521, repeat31 h z i%2 = (Rays.size n 923521 i:ℤ)%2 := by
  refine uniform_parity p ?_
  intro i hi
  exact (hz.1.pos _ (by omega : (i+(31-offset h))%31<31)).2.trans (back_parity h hi)

theorem repeat_flip (hz : Wins (width h) (cap h) s σ z) (ne : σ ≠ 0)
    (hd : 923521 ≤ n) (p : n%1847042 = 29791*Grid31.residue h) :
    ∀ i < 923521, repeat31 h z ((n-1-i)%923521) = σ * repeat31 h z i := by
  intro i hi
  unfold repeat31 tiles rot
  rw [flip_piece hd p hi]
  exact hz.1.law.resolve_left ne _ (by omega)

end
end Shortest.Frequency
