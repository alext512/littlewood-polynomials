import Sw.PoleRemoved

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem tone_aeval (P : ℂ[X]) (v : Seq ℂ) (z : ℂ) (d : ℕ) :
    tone z d (aeval jump P v) = aeval jump P (tone z d v) := by
  funext i
  simp only [tone,signal,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    by rw [Nat.add_right_comm i k,mul_left_comm]

theorem pure (hd : 0 < d) (prim : IsPrimitiveRoot z d) (kill : act (phi d) v = 0) :
    Eigen z (aeval jump (removed d z) v) := by
  have g : step z (aeval jump (removed d z) v) = 0 := by
    rw [step,←Module.End.mul_apply,←map_mul,removed_id hd prim,cast,agrees,kill]
  intro i
  have h := congrFun g i
  rwa [step_apply,Pi.zero_apply,sub_eq_zero] at h

theorem read_top (hd : 0 < d) (prim : IsPrimitiveRoot z d) (kill : act (phi d) v = 0) :
    (d:ℂ)*aeval jump (removed d z) v 0 = slope d z * entry d v z := by
  have nz := prim.ne_zero hd.ne'
  have e : tone z d v = fun j => entry d v z * z^j := by
    funext j
    rw [entry,mul_comm]
    simpa only [zero_add] using (tone_eigen prim.pow_eq_one nz (period kill)).run 0 j
  rw [←(pure hd prim kill).tone_at nz,tone_aeval,e,Spectrum.harmonic,derivative_at hd prim,pow_zero,mul_one]

theorem deleted_value (hd : 0 < d) (prim : IsPrimitiveRoot z d)
    (out : aeval z F ≠ 0) (kill : act (phi d) (top d b F u) = 0) :
    aeval jump (deleted d b F z) u 0 =
      z^b * beta d b F (top d b F u) z * slope d z^(b+1) * aeval z F := by
  have pc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have nz := prim.ne_zero hd.ne'
  have s := slope_live hd prim
  have a := read_top hd prim kill
  rw [deleted_run,beta]
  calc
    _ = (slope d z * entry d (top d b F u) z)/d := (eq_div_iff pc).mpr (by rw [mul_comm,a])
    _ = _ := by field_simp; ring

end Poles

end
end Shortest.Frequency
