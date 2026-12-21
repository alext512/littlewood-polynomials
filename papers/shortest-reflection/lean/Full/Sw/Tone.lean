import Sw.Toll
import Symmetry.Period

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

def tone (z : ℂ) (d : ℕ) (u : Seq ℂ) : Seq ℂ :=
  fun i => ∑ j ∈ range d, z⁻¹^j*u (i+j)

def Eigen (z : ℂ) (u : Seq ℂ) := ∀ i, u (i+1) = z * u i

variable {z : ℂ} {d e j m : ℕ} {u v : Seq ℂ}

theorem tone_add : tone z d (u+v) = tone z d u + tone z d v := by
  funext i
  simp [tone,mul_add,sum_add_distrib]

theorem tone_act (A : ℤ[X]) :
    act A (tone z d u) = tone z d (act A u) := by
  funext i
  rw [act_range A _ _ (Nat.lt_succ_self _),tone]
  simp only [tone,act_range A _ _ (Nat.lt_succ_self _),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    by rw [Nat.add_right_comm i b,mul_left_comm]

theorem tone_comm : tone z d (tone z e v) = tone z e (tone z d v) := by
  funext i
  simp only [tone,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    by rw [Nat.add_right_comm i b,mul_left_comm]

theorem tone_eigen (hz : z^d = 1) (nz : z ≠ 0) (h : Repeats d v) :
    Eigen z (tone z d v) := by
  intro i
  apply mul_left_cancel₀ (inv_ne_zero nz)
  rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  let f (j : ℕ) := z⁻¹^j*v (i+j)
  have he : f d = f 0 := by simp [f,h i,inv_pow,hz]
  have sum : ∑ j ∈ range d, f (j+1) = ∑ j ∈ range d, f j := by
    have g := sum_range_succ' f d
    rw [sum_range_succ,he] at g
    exact add_right_cancel g.symm
  simp only [tone,mul_sum,← pow_succ',Nat.add_assoc,Nat.add_comm 1]
  simpa only [f,pow_succ',mul_assoc] using sum

theorem Eigen.run (h : Eigen z v) (i j : ℕ) : v (i+j) = z^j*v i := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,h,ih,pow_succ',mul_assoc]

theorem Eigen.op (h : Eigen z v) (A : ℤ[X]) (i : ℕ) :
    act A v i = aeval z A * v i := by
  induction A using Polynomial.induction_on' with
  | add P Q hp hq => rw [act_add,Pi.add_apply,hp,hq,map_add,add_mul]
  | monomial n a =>
    rw [act_mono,h.run,← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,mul_assoc]
    rfl

theorem Eigen.tone_at (h : Eigen z v) (nz : z ≠ 0) (d i : ℕ) :
    tone z d v i = d*v i := by
  simp [tone,h.run,← mul_assoc,inv_pow,nz]

theorem period {e : ℕ} (h : act (phi e) v = 0) : Repeats e v :=
  repeats_iff.mpr (act_kill (cyclotomic.dvd_X_pow_sub_one e ℤ) h)

theorem tone_off (he : 0 < e) (h : act (phi e) v = 0) (hz : z^d = 1) (nz : z ≠ 0)
    (hne : ¬ IsPrimitiveRoot z e) (hper : Repeats d v) :
    tone z d v = 0 := by
  haveI : NeZero e := ⟨he.ne'⟩
  have ne : aeval z (phi e) ≠ 0 := by
    simpa [phi,aeval_def,eval₂_eq_eval_map,← IsRoot.def,isRoot_cyclotomic_iff] using hne
  funext i
  have g := (tone_eigen hz nz hper).op (phi e) i
  rw [tone_act,h] at g
  exact (mul_eq_zero.mp (g.symm.trans (by simp [tone]))).resolve_left ne

end
end Shortest.Frequency
