import LocalXII.IntegerRound

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
open Cost
variable {d n k D s q v r u i : ℕ} {H F V : ℤ[X]} {A B : ℝ[X]} {m g : ℕ → ℕ} {mode : Option ℤ}

theorem scale_mod {R : Type} [CommRing R] {P : R[X]} (hp : P.Monic) (a : R) (Q : R[X]) :
    (C a * Q)%ₘ P = C a * (Q%ₘ P) := by
  rw [← AdjoinRoot.modByMonicHom_mk hp,← AdjoinRoot.modByMonicHom_mk hp Q,
    _root_.map_mul,AdjoinRoot.mk_C,C_mul',← map_smul]
  rw [Algebra.smul_def,AdjoinRoot.algebraMap_eq]

theorem scaledBy.hasse (e : scaledBy q F A) (j : ℕ) :
    scaledBy q (hasseDeriv j F) (hasseDeriv j A) := by
  intro i
  rw [hasseDeriv_coeff,hasseDeriv_coeff,Int.cast_mul,Int.cast_natCast,e,mul_left_comm]

def aimTop (s _D : ℕ) (g : ℕ → ℕ) (F : ℤ[X]) :=
  hasseDeriv (g s) F %ₘ cyclotomic s ℤ

def aimBottom (s D q : ℕ) (g : ℕ → ℕ) := 2 * fee g D s * q

theorem aim_integer (hs : 0 < s) (h : scaledBy q F A) :
    scaledBy (aimBottom s D q g) (aimTop s D g F) (aim s D g A) := by
  apply scaledBy.of_eq
  rw [aimTop,Polynomial.map_modByMonic toReal (cyclotomic.monic _ _),map_cyclotomic,
    (h.hasse (g s)).eq,scale_mod (cyclotomic.monic _ _),
    aim,scale_mod (cyclotomic.monic _ _),← mul_assoc,← C_mul]
  have e : (0:ℝ) < fee g D s := by exact_mod_cast fee_pos hs g D
  rw [aimBottom,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(fee g D s:ℝ)*q * (2*(fee g D s:ℝ))⁻¹ = q by field_simp]

def avoidZero (k : ℕ) (mode : Option ℤ) (H V : ℤ[X]) (t : ℕ) :=
  eval 1 V * (2*(t:ℤ)) * (if mode.isSome then 2 else 1) = -eval 1 (hasseDeriv k H)

theorem read_one (Q : ℤ[X]) : eval 1 (Q.map toC) = ((eval 1 Q : ℤ):ℂ) := by
  rw [eval_map]
  have eq := Polynomial.eval₂_at_apply (p:=Q) toC 1
  rw [map_one] at eq
  exact eq

theorem avoid_iff (k : ℕ) (mode : Option ℤ) (H V : ℤ[X]) (t : ℕ) (pt : 0 < t) :
    eval (1:ℂ) (V.map toC) = (-(jet 1 k (H.map toC)) / copies mode) / (2*t) ↔
      avoidZero k mode H V t := by
  have e : copies mode ≠ 0 := by cases mode <;> norm_num [copies]
  rw [jet,hasse_map,read_one,read_one,eq_div_iff (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr pt.ne')),eq_div_iff e]
  cases mode <;> simp only [avoidZero,copies,Option.isSome,if_true,Bool.false_eq_true,if_false] <;>
    exact_mod_cast Iff.rfl

end Direct

end
end LocalXII
