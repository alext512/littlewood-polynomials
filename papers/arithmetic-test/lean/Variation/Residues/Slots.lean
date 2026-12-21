import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

open Finset
namespace Residues

def res (p : ℕ) (j : ℤ) := (j % p).toNat

def site (J : ℕ) (x : ℤ) (d : ℕ) : ℤ := x + ↑(d*J)

variable {J p q a b : ℕ} {x y : ℤ}

theorem res_lt (hp : 0 < p) (x : ℤ) : res p x < p := by
  have pos : 0 < (p : ℤ) := by omega
  exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)

theorem res_iff (hp : 0 < p) : res p x = res p y ↔ x ≡ y [ZMOD (p:ℤ)] := by
  have pos : 0 < (p : ℤ) := by omega
  have a := Int.emod_nonneg x pos.ne'
  have b := Int.emod_nonneg y pos.ne'
  unfold res Int.ModEq
  omega

theorem cancels (hp : 0 < p) (cop : J.Coprime p)
    (e : res p (site J x a) = res p (site J x b)) : a ≡ b [MOD p] := by
  have c := (res_iff hp).mp e
  have d : (↑(a*J):ℤ) ≡ ↑(b*J) [ZMOD (p:ℤ)] :=
    Int.ModEq.add_left_cancel (Int.ModEq.refl x) c
  exact Nat.ModEq.cancel_right_of_coprime cop.symm (Int.natCast_modEq_iff.mp d)

theorem retained (hp : 0 < p) (hd : p ∣ J) (i : ℕ) (x : ℤ) :
    res p (site J x i) = res p x := by
  rw [res_iff hp]
  exact ((Int.modEq_zero_iff_dvd.mpr
    (show (p:ℤ) ∣ ↑(i*J) from Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd i))).add_left x
    |>.trans (by rw [add_zero]))

theorem pair_slots (hp : 0 < p) (hq : 0 < q)
    (jp : J.Coprime p) (jq : J.Coprime q) (pq : p.Coprime q)
    (ha : a < p*q) (hb : b < p*q)
    (e : (res p (site J x a), res q (site J x a)) =
      (res p (site J x b), res q (site J x b))) : a = b := by
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have t := (Nat.modEq_and_modEq_iff_modEq_mul pq).mp
    ⟨cancels hp jp l,cancels hq jq r⟩
  exact t.eq_of_lt_of_lt ha hb

end Residues
