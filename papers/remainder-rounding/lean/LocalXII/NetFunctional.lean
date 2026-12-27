import LocalXII.NetFormula
import LocalXII.IntegerAim
import SignReserve.Column

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
abbrev Dual (G : ℤ[X]) := RV G.natDegree →ₗ[ℝ] ℝ

theorem on_basis (f : Dual G) (v : RV G.natDegree) :
    ∑ i, v i * f (Pi.single i (1:ℝ)) = f v := by
  have E : ∑ i, v i • (Pi.single i 1 : RV G.natDegree) = v := by
    ext j
    simp [sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f E

def linear (mon : G.Monic) (f : Dual G) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∑ i : Fin G.natDegree,
    (p %ₘ SignReserve.lifts ℂ G).coeff i * (f (Pi.single i 1) : ℂ)
  map_add' p r := by
    simp only [add_modByMonic,coeff_add,add_mul,sum_add_distrib]
  map_smul' c p := by
    rw [← C_mul',Direct.scale_mod (P:=SignReserve.lifts ℂ G) (mon.map _)]
    simp only [RingHom.id_apply,smul_eq_mul,coeff_C_mul,mul_assoc,mul_sum]

theorem linear_kill (mon : G.Monic) (f : Dual G)
    (p : ℂ[X]) (hp : SignReserve.lifts ℂ G ∣ p) : linear mon f p = 0 := by
  have e := (modByMonic_eq_zero_iff_dvd
    (show (SignReserve.lifts ℂ G).Monic from mon.map _)).mpr hp
  simp [linear,e]

theorem linear_at (mon : G.Monic) (f : Dual G) (i : ℕ) :
    linear mon f (X^i) = (f (realCol (column G) i) : ℂ) := by
  rw [← on_basis f,Complex.ofReal_sum]
  let a := algebraMap ℤ ℂ
  have e : X^i %ₘ SignReserve.lifts ℂ G = Polynomial.map a (X^i %ₘ G) := by
    rw [Polynomial.map_modByMonic a mon,Polynomial.map_pow,map_X]; rfl
  change (∑ j : Fin G.natDegree, (X^i %ₘ SignReserve.lifts ℂ G).coeff j *
    (f (Pi.single j 1) : ℂ)) = _
  rw [e]
  apply sum_congr rfl
  intro j _
  simp [coeff_map,a,realCol,toR,column]

end Sampling

end
end LocalXII
