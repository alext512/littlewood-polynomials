import Sw.DeltaValue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

def multiplier (d b : ℕ) (Q : ℤ[X]) (z : ℂ) :=
  2 * b.factorial * (z*aeval z (derivative (phi d)))^b * aeval z Q

theorem change_at (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (e : A = phi d^b*Q) (G : ℤ[X]) :
    (∀ i < b, value (C 2*A*G) i z = 0) ∧
    value (C 2*A*G) b z = multiplier d b Q z * aeval z G := by
  obtain ⟨low,high⟩ := val_power ((point pd prim).mp (dvd_refl _)) b (Q*G)
  rw [e,mul_assoc,mul_assoc]
  refine ⟨fun i h => by rw [val_scale,low i h,mul_zero],?_⟩
  rw [val_scale,high,map_mul,multiplier]
  push_cast
  ring

theorem paper_32 (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (e : A = phi d^b*Q) (w : ℂ) :
    (∃ G : ℤ[X], G.natDegree < d.totient ∧ value (C 2*A*G) b z = w) ↔
    ∃ x : ringAt z, w = multiplier d b Q z * (x:ℂ) := by
  constructor
  · rintro ⟨G,_,rfl⟩
    exact ⟨atRoot z G,(change_at pd prim e G).2⟩
  rintro ⟨x,rfl⟩
  obtain ⟨T,rfl⟩ := atRoot_surjective z x
  obtain ⟨G,g,h⟩ := reduce_one T pd
  refine ⟨G,g,?_⟩
  rw [(change_at pd prim e G).2,(root_iff pd prim).mpr h,atRoot_val]

theorem power_shift (prim : IsPrimitiveRoot z d) (b : ℕ) (Y : ℤ[X]) :
    value ((X^d-1)^b*Y) b z = (b.factorial:ℂ)*(d:ℂ)^b*aeval z Y := by
  have e : aeval z ((X:ℤ[X])^d-1) = 0 := by rw [map_sub,map_pow,aeval_X,map_one,prim.pow_eq_one,sub_self]
  have g := congrArg (aeval z) (power_der d)
  rw [map_mul,map_mul,aeval_X,aeval_C,map_pow,aeval_X,prim.pow_eq_one,mul_one] at g
  rw [(val_power e b Y).2,g]
  simp

end Adjustments

end
end Shortest.Frequency
