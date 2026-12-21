import Sw.DeltaMean

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem available (hv : v ∈ s.flex) (r : ℕ) (T : ℤ[X]) :
    ∃ G : ℤ[X], G.natDegree < (idx v).totient ∧
      ∀ z : ℂ, IsPrimitiveRoot z (idx v) →
        value (C 2*s.change r v*G) (s.start v) z =
          2*((s.start v).factorial:ℂ)*(v.1:ℂ)^height s v r*aeval z T := by
  have hp := (Frame.flex_member s v hv).1
  have pd := idx_pos (mem_filter.mp hv).1
  obtain ⟨B,h⟩ := Frame.tuned hv r
  obtain ⟨G,a,e⟩ := reduce_one (B*T) pd
  refine ⟨G,a,fun z hz => ?_⟩
  have u := (point pd hz).mp e
  have g := (point pd hz).mp h
  rw [map_sub,map_mul,sub_eq_zero] at u
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_sub,map_one,map_pow,aeval_X,aeval_C,
    sub_eq_zero] at g
  have t := point_der hp (rfl : idx v=v.1^(v.2+1)) hz
  have c := change_at pd hz (b:=s.start v) (Q:=s.rest r v) (Frame.strip hv r) G
  rw [c.2,multiplier,←u]
  have x := congrArg (fun w : ℂ => w*(z*aeval z (derivative (phi (idx v))))^s.start v) g
  dsimp only at x
  rw [mul_assoc,←mul_pow,t,idx,Nat.cast_pow,←pow_mul] at x
  rw [height]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast,←pow_add] at x
  rw [x,idx]
  ring

end Adjustments

end
end Shortest.Frequency
