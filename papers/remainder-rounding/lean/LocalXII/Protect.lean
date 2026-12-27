import LocalXII.Jump
import LocalXII.MixKeep
import LocalXII.ReflectedJet

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve

variable {m g b : ℕ → ℕ} {D n s k : ℕ} {J H : ℤ[X]} {A U : ℝ[X]} {mode : Option ℤ}

def RightSign (mode : Option ℤ) (k : ℕ) :=
  ∀ σ, mode = some σ → σ = (-1:ℤ)^k

def Protect (m g : ℕ → ℕ) (H : ℤ[X]) (mode : Option ℤ) :=
  m 1 < g 1 → RightSign mode (m 1) → jet 1 (m 1) (H.map toC) ≠ 0

def forbidden (k : ℕ) (H : ℤ[X]) (mode : Option ℤ) : Option ℂ :=
  some (-(jet 1 k (H.map toC)) / copies mode)

theorem one_jump (hd : 1 ≤ D) (keep : layers D b ∣ J) (le : k ≤ b 1) :
    (X-1)^k ∣ J.map toC := by
  have h := Polynomial.map_dvd toC ((pow_dvd_pow _ le).trans ((layer_one hd b).trans keep))
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] at h
  exact h

theorem mix_jet_one (right : RightSign mode k) (wide : 2*k ≤ n-1)
    (low : (X-1)^k ∣ J.map toC) (short : J.natDegree < n) :
    jet 1 k ((mix n J mode).map toC) = copies mode * jet 1 k (J.map toC) := by
  rw [mix_map]
  cases mode with
  | none => rw [mix,copies,one_mul]
  | some σ =>
    have deg : (J.map toC).natDegree ≤ n-1 := natDegree_map_le.trans (by omega)
    rw [mix,copies,jet_add,jet_C_mul,reversed_at_one low deg wide,right _ rfl,
      Int.cast_pow,Int.cast_neg,Int.cast_one,← mul_assoc,Arithmetic.sign_sq,one_mul,two_mul]

theorem Jump.protect (e : Finish m g D s) (size : (layers D g).natDegree ≤ D)
    (long : 100*D^7 ≤ n) (old : Protect m (before g s) H mode)
    (c : Jump s D n g A (forbidden (m 1) H mode) J U) :
    Protect m g (H+mix n J mode) mode := by
  intro gt right
  have pair := mem_Icc.mp e.mem
  have hd := pair.1.trans pair.2
  have n0 := (long_enough hd long).1
  have dj := c.short
  have fit : J.natDegree < n := by omega
  rw [Polynomial.map_add,jet_add]
  by_cases earlier : m 1 < before g s 1
  · have hm := mix_member fit (layer_rc hd _) c.keep mode
    rw [jet_flat _ _ _ (one_jump hd hm earlier),add_zero]
    exact old earlier right
  have one : s = 1 := by
    by_contra ne
    rw [before,if_neg (Ne.symm ne)] at earlier
    omega
  subst s
  have atone := e.added
  have eq : m 1 = before g 1 1 := by omega
  have sel := c.onTop _ rfl rfl
  rw [← eq] at sel
  have bound := layer_bound (s:=1) (mem_Icc.mpr ⟨le_rfl,hd⟩) size
  have bot := one_jump hd c.keep (k:=m 1) eq.le
  rw [mix_jet_one right (by omega) bot fit]
  have ok : copies mode ≠ 0 := by cases mode <;> norm_num [copies]
  intro hz
  apply sel
  apply (eq_div_iff ok).mpr
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_right hz

end
end LocalXII
