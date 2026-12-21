import Sw.Position

namespace Shortest
open Reflection

variable {N v w R C a : ℕ} {u z : Word}

theorem middle_pair (hR : N%1847042 = 29791*42)
    (i : ℕ) (hi : i < 31) :
    N ≡ address 14895 ((Block14.mate 20 i + 11)%31) +
      address 14895 ((i+11)%31) + 1 [MOD 923521] := by
  unfold Nat.ModEq address Block14.mate
  omega

theorem middle_reflect (hR : N%1847042 = 29791*42)
    (H : Profile 31 29791 a 14 0 (poly N u) z) {σ : ℤ} (h : Signed N σ u) :
    Block14.Reflects 20 σ (rot 11 (piece z 14895)) := by
  intro i hi
  have he := h.weights
    (address_lt (by decide : 14895 < 29791) (by omega : (i+11)%31 < 31))
    (address_lt (by decide : 14895 < 29791) (by omega : (Block14.mate 20 i+11)%31 < 31))
    (middle_pair hR i hi)
  have ex (i : ℕ) : Reflection.weight N 923521 u i = (31:ℤ)^a * z i := Profile.site _ _ H i
  rw [ex,ex,mul_left_comm σ] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (31:ℤ) ≠ 0)) he

def scale31 : ℕ := 31^1151147

def Cap (N C : ℕ) := N+923521 ≤ 923521*((C+1)*scale31)

theorem under_cap (hN : Cap N C) (hc : C ≤ 23) : N ≤ 31^1151153 := by
  have he : N ≤ 923521*(C+1)*scale31 := by
    unfold Cap at hN
    rw [← Nat.mul_assoc] at hN
    exact (Nat.le_add_right _ _).trans hN
  rw [show 1151153 = 6+1151147 by decide,pow_add]
  have hx : 923521*(C+1) ≤ 31^6 := by clear he hN; omega
  unfold scale31 at he
  exact he.trans (Nat.mul_le_mul_right _ hx)

theorem at_critical (hN : Cap N C) (hc : C ≤ 23) (hR : N%1847042 = 29791*R)
    (hv : v ≤ 31) (hp : ∀ i < 31, raw R ((i+v)%31) = if i < w then 1 else 0)
    (hu : Signs N u) (ho : Vanishes N 1028812373984 u) :
    ∃ z, Profile 31 29791 1151147 14 0 (poly N u) z ∧
      Block14.Pass w C (rot v (piece z 14895)) := by
  have H := thirty_one (s:=14) (ρ:=0) (by decide) (by decide) (by decide)
    (under_cap hN hc) hu ho
  obtain ⟨z,hz⟩ := H
  exact ⟨z,hz,piece_pass hz le_rfl hu (D:=scale31) rfl hN hR (by decide) hv hp⟩

theorem first_excluded (hN : Cap N 1) (hR : N%1847042 = 29791*14)
    (hu : Signs N u) : ¬Vanishes N 1028812373984 u := by
  intro ho
  obtain ⟨z,_,hz⟩ := at_critical (w:=14) hN (by decide) hR (v:=0) (by decide)
    (by intro i hi; unfold raw; split_ifs <;> omega) hu ho
  exact Block14.decisive.1 _ hz

theorem second_excluded (hN : Cap N 2) (hR : N%1847042 = 29791*28)
    (hu : Signs N u) : ¬Vanishes N 1028812373984 u := by
  intro ho
  obtain ⟨z,_,hz⟩ := at_critical (w:=28) hN (by decide) hR (v:=0) (by decide)
    (by intro i hi; unfold raw; split_ifs <;> omega) hu ho
  exact Block14.decisive.2.1 _ hz

theorem third_excluded (hN : Cap N 4) (hR : N%1847042 = 29791*42)
    (hu : Signs N u) (ho : Vanishes N 1028812373984 u) : ¬EitherSign N u := by
  intro e
  obtain ⟨z,H,hz⟩ := at_critical (w:=20) hN (by decide) hR (v:=11) (by decide)
    (by intro i hi; unfold raw; split_ifs <;> omega) hu ho
  apply Block14.no_reflection hz
  exact e.imp (middle_reflect hR H) (middle_reflect hR H)

end Shortest
