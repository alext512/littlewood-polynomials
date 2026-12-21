import Sw.DeltaChange
import Sw.BigCharge

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem free_at (hv : v ∈ s.flex) (h : Wide s v r A F)
    (prim : IsPrimitiveRoot z (idx v)) :
    value A (s.start v) z =
      ((s.start v).factorial : ℂ)*(v.1:ℂ)^(v.2*s.start v)*aeval z F := by
  have g := h.hit
  rw [←Frame.full_step hv] at g
  have t := val_same (idx_pos (mem_filter.mp hv).1) prim g
  have p := (Frame.flex_member s v hv).1
  have pc : (v.1:ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
  have a : ((C (v.1:ℤ))^s.start v) = C ((v.1:ℤ)^s.start v) := (map_pow ..).symm
  rw [a,val_scale,power_shift prim] at t
  push_cast at t
  apply mul_left_cancel₀ (pow_ne_zero (s.start v) pc)
  rw [t,idx,Nat.cast_pow,pow_succ,mul_pow,←pow_mul]
  ring

theorem free_project (hv : v ∈ s.flex) (h : Wide s v r A F)
    (l : A.natDegree < n)
    (e : p=v.1) (m1 : m=p^v.2) (hi : i < p*m) :
    Fibers.project p m (Fibers.integral (Shortest.row n A.coeff (s.start v) (p*m))) i =
      Fibers.project p m (Fibers.integral
        (fun j => (((s.start v).factorial:ℤ)*p^(v.2*s.start v))*F.coeff j)) i := by
  subst p
  have hp := (Frame.flex_member s v hv).1
  have hm : 0 < m := m1.symm ▸ pow_pos hp.pos _
  have pd := Nat.mul_pos hp.pos hm
  obtain ⟨z,prim⟩ : ∃ z : ℂ, IsPrimitiveRoot z (v.1*m) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ pd.ne'⟩
  have data : idx v = v.1*m := by rw [m1,idx,pow_succ']
  apply Fibers.unique_projection hp m1 prim _ _ _ hi
  rw [← Fibers.keeps hp hm prim, Fibers.projected_moment hp hm prim, poly_recover l,
    Fibers.read_poly]
  let g : ℤ := (s.start v).factorial*(v.1:ℤ)^(v.2*s.start v)
  have bd : F.natDegree < v.1*m := h.len.trans_le ((Nat.totient_le _).trans_eq data)
  have u : poly (v.1*m) (fun j => g*F.coeff j) = C g*F := by
    trans C g * poly (v.1*m) F.coeff
    · simp [poly,Obstruction.polynomial,map_mul,mul_assoc,mul_sum]
    rw [poly_recover bd]
  change value A (s.start v) z = aeval z (poly _ (fun j => g*F.coeff j))
  have prim' : IsPrimitiveRoot z (idx v) := by rwa [data]
  rw [free_at hv h prim',u,map_mul,aeval_C]
  simp [g]

end Adjustments

end
end Shortest.Frequency
