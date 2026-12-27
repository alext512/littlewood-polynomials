import LocalXII.SpectrumC
import LocalXII.Reciprocal
import Mathlib.RingTheory.AdjoinRoot

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Orbit
open SignReserve
variable {L G : ℤ[X]} {n d D k s t j : ℕ} {z : ℂ}

open AdjoinRoot

theorem unit_X (h : Signed L d) (c : GcdOf L d G) :
    IsUnit (root G) := by
  obtain ⟨P,hP⟩ := (X_dvd_iff.mpr (show (1-L).coeff 0 = 0 by simp [h.constant]))
  have z := mk_eq_zero (f:=G) |>.mpr c.base
  have p := congrArg (mk G) hP
  rw [_root_.map_sub,map_one,z,sub_zero,_root_.map_mul,mk_X] at p
  exact isUnit_of_mul_eq_one _ _ p.symm

def step (h : Signed L d) (c : GcdOf L d G) : (AdjoinRoot G)ˣ := (unit_X h c).unit

theorem positive (h : Signed L d) (c : GcdOf L d G) (hj : 0 < j) :
    aeval (root G ^ j) L = 0 := by
  rw [← expand_aeval,aeval_eq,mk_eq_zero]
  exact c.all h hj

theorem reverse_dvd (h : Signed L d) (c : GcdOf L d G) : G ∣ G.reverse := by
  rw [← spectrum_eq h c (D:=d) le_rfl,layers_reverse h.pos]
  exact dvd_mul_left _ _

theorem ann_inverse (h : Signed L d) (c : GcdOf L d G) (hj : 0 < j) :
    aeval ((↑((step h c)⁻¹) : AdjoinRoot G) ^ j) L = 0 := by
  let r : AdjoinRoot G := ↑((step h c)⁻¹)
  letI : Invertible r := ⟨root G,Units.mul_inv (step h c),Units.inv_mul (step h c)⟩
  have ev : aeval (root G) (expand ℤ j L).reverse = 0 := by
    rw [aeval_eq,mk_eq_zero]
    obtain ⟨R,e⟩ := c.all h hj
    rw [e,reverse_mul_of_domain]
    exact dvd_mul_of_dvd_left (reverse_dvd h c) _
  rw [← expand_aeval]
  exact (eval₂_reverse_eq_zero_iff (algebraMap ℤ (AdjoinRoot G)) r (expand ℤ j L)).mp ev

theorem annihilates (h : Signed L d) (c : GcdOf L d G) (b : ℤ) (ne : b ≠ 0) :
    aeval (↑((step h c)^b) : AdjoinRoot G) L = 0 := by
  cases b with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Units.val_pow_eq_pow_val]
    exact positive h c (Nat.pos_of_ne_zero (fun e => ne (by simp [e])))
  | negSucc j =>
    rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]
    exact ann_inverse h c (Nat.succ_pos j)

def columnZ (h : Signed L d) (c : GcdOf L d G) (b : ℤ) : ZV G.natDegree :=
  fun i => (modByMonicHom c.monic (↑((step h c)^b) : AdjoinRoot G)).coeff i.val

theorem columnZ_nat (h : Signed L d) (c : GcdOf L d G) (i : ℕ) :
    columnZ h c i = column G i := by
  funext j
  rw [columnZ,zpow_natCast,Units.val_pow_eq_pow_val]
  change (modByMonicHom c.monic ((mk G) X ^ i)).coeff _ = _
  rw [← _root_.map_pow,modByMonicHom_mk]
  rfl

end Orbit

end
end LocalXII
