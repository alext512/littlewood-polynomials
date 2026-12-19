import Symmetry.Lengths
import Symmetry.ShortLift
import Symmetry.Pairing
import Obstruction.Interval

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The length assumptions used to construct the parity witness.
The displayed choice of n gives the required extra room. -/

structure Frame (t s k L Z n : ℕ) : Prop extends Setup t s k L Z n where
  zmod : Z%29 = 1
  rem : n%29 = 18
  lo : 3*mass s ≤ 2*n
  hi : 3*n < 5*mass s
  dyadic : ∃ a : ℕ, Z*2^a ∣ n ∧ k < 2^a
  room : 4*mass s + 3*(k*(29*Z-1)) ≤ 3*n

variable {t s k L Z n : ℕ}

theorem chosen_frame (a : Base L) (p : 0 < t) (ht : 8 ∣ t) (e : s = 135488*t)
    (ke : k = 28*s+4) (z : Z = enlarge L) (ne : n = selectN (spacing t Z) (mass s)) :
    Frame t s k L Z n := by
  have setup := select_setup a p ht e ke z ne
  have hz : Z%29 = 1 := z.symm ▸ a.residue
  have pos : 0 < spacing t Z := by
    have := a.nonzero
    rw [spacing,z]
    positivity
  have size : Z ≤ 2^133000 := z.symm ▸ a.generous
  obtain ⟨le,hi,_,margin⟩ := select_zone pos (mass_margin p e size)
  rw [← ne] at le hi margin
  have d : k+200 ≤ 2^(28*t) :=
    setup.k_size.trans (n_two_le (by omega))
  refine ⟨setup,hz,?_,le.le,hi,⟨28*t,?_,by omega⟩,?_⟩
  · rw [ne]
    exact select_mod (spacing_mod t hz) _
  · rw [ne,selectN]
    exact dvd_mul_right _ _
  · have u : k*(29*Z-1) ≤ 29*spacing t Z := by
      exact (Nat.mul_le_mul (by omega : k ≤ 2^(28*t)) (Nat.sub_le (29*Z) 1)).trans
        (le_of_eq (by unfold spacing; ring))
    omega

theorem family_frame (p : 0 < t) (ht : 8 ∣ t) :
    Frame t (135488*t) (28*(135488*t)+4) basic (enlarge basic) (lengthAt t) :=
  chosen_frame basic_spec p ht rfl rfl rfl rfl

namespace Frame

theorem zpos (h : Frame t s k L Z n) : 0 < Z := by have := h.zmod; omega

theorem cop (h : Frame t s k L Z n) : Z.Coprime 29 :=
  Nat.coprime_comm.mpr ((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr
    (fun d => by have := Nat.mod_eq_zero_of_dvd d; have := h.zmod; omega))

theorem even (h : Frame t s k L Z n) : n % 2 = 0 := by
  obtain ⟨a,d,b⟩ := h.dyadic
  have hk := h.k_pos
  have ha : a ≠ 0 := by intro e; rw [e,pow_zero] at b; omega
  exact Nat.mod_eq_zero_of_dvd
    (dvd_trans (dvd_pow_self _ ha) (dvd_trans (dvd_mul_left _ _) d))

theorem big (h : Frame t s k L Z n) : 2 ≤ n := by
  have a := h.lo
  have b : 0 < mass s := Nat.pow_pos (by decide)
  omega

theorem layout (h : Frame t s k L Z n) : Obstruction.Layout n s := by
  have a := h.lo
  have b := h.hi
  rw [mass,pow_succ'] at a b
  have c := h.index
  have d := h.positive
  have e : 29 ≤ 29^s := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 1 ≤ s)
  exact Obstruction.from_length h.even (Or.inl h.rem) (by omega) (by omega)

theorem integer (h : Frame t s k L Z n) : ∃ V, Matched n s k Z V ∧ V.natDegree < n := by
  obtain ⟨a,d,w⟩ := h.dyadic
  obtain ⟨H,m⟩ := odd_lift h.zmod h.order h.rem d w
  have b : 29 ≤ mass s := by
    unfold mass
    simpa using Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 1 ≤ s+1)
  have f := h.room
  have r : k*Z ≤ k*(29*Z-1) := Nat.mul_le_mul_left _ (by have := h.zpos; omega)
  exact m.bounded h.zpos (by omega)

theorem means (h : Frame t s k L Z n) : ∃ w, Means n s k Z w := by
  let b := n-k*(29*Z-1)
  have p := h.room
  have c : 0 < mass s := Nat.pow_pos (by decide)
  have b0 : 0 < b := by unfold b; omega
  have width : b+k*(29*Z-1) ≤ n := by unfold b; omega
  have size : 4*mass s ≤ 3*b := by unfold b; omega
  obtain ⟨w,W,E,M⟩ := box_means (by have := h.big; omega : 0 < n) b0 h.k_pos h.zpos
    h.cop width (s := s) size pattern (fun i _ => pattern_size i) pattern_balance
  exact ⟨w,W,E,M⟩

end Frame

end

end Symmetry
