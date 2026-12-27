import LocalXII.ClearD
import LocalXII.Jump

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

def ticket (s D : ℕ) (b : ℕ → ℕ) (R : ℤ[X]) :=
  R.natDegree < s.totient ∧
  cyclotomic s ℤ ∣ (fee b D s:ℤ[X]) - R * generator b D s

theorem tickets (hs : s ∈ Icc 1 D) (b : ℕ → ℕ) : ∃ R, ticket s D b R := by
  obtain ⟨R,h⟩ := XII.scalar_witness (generator_cost b hs)
  rw [map_natCast] at h
  have hp := cyclotomic.monic s ℤ
  refine ⟨_,rem_degree (R:=ℤ) (mem_Icc.mp hs).1 R,?_⟩
  have a := dvd_mul_of_dvd_left (Input.residue hp R) (generator b D s)
  rw [sub_mul] at a
  convert dvd_sub h a using 1
  abel

theorem ticket_value (hs : s ∈ Icc 1 D) {R : ℤ[X]} (f : ticket s D b R) (U : ℤ[X])
    (z : ℂ) (hz : IsPrimitiveRoot z s) :
    jet z (b s) ((layers D b * ((R*U)%ₘ cyclotomic s ℤ)).map toC) =
      (fee b D s:ℂ) * eval z (U.map toC) := by
  have p : 0 < s := (mem_Icc.mp hs).1
  letI : NeZero s := ⟨p.ne'⟩
  have dv := Polynomial.map_dvd toC f.2
  rw [map_cyclotomic,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_natCast] at dv
  have v := (dvd_iff_isRoot.mpr (show IsRoot (cyclotomic s ℂ) z from
    isRoot_cyclotomic_iff.mpr hz)).trans dv
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_natCast,eval_mul,sub_eq_zero] at v
  rw [layer_jet hs hz,eval_rem toC _ p hz,Polynomial.map_mul,eval_mul,v]
  ring

def aim (s D : ℕ) (b : ℕ → ℕ) (A : ℝ[X]) :=
  (C (2*(fee b D s:ℝ))⁻¹ * hasseDeriv (b s) A) %ₘ cyclotomic s ℝ

structure Rounding (s D : ℕ) (b : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ)
    (U R : ℤ[X]) : Prop where
  inverse : ticket s D b R
  degree : U.natDegree < s.totient
  close : ∀ i, |(U.map toReal - aim s D b A).coeff i| ≤ roundingRadius bad
  avoids : ∀ c, bad.map (fun x : ℂ => x/(2*fee b D s)) = some c → eval (1:ℂ) (U.map toC) ≠ c

theorem rounds (hs : s ∈ Icc 1 D) (b : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ) :
    ∃ U R, Rounding s D b A bad U R := by
  obtain ⟨R,p⟩ := tickets hs b
  obtain ⟨U,hu,m,d⟩ := grid_round (show (aim s D b A).natDegree < s.totient from
    rem_degree (mem_Icc.mp hs).1 _) (bad.map fun x : ℂ => x/(2*fee b D s))
  rw [radius_map] at m
  exact ⟨U,R,p,hu,m,d⟩

end Schedule

end
end LocalXII
