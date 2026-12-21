import Sw.PoleEntry

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

def slope (d : ℕ) (z : ℂ) := aeval z (derivative (phi d))

theorem slope_id (hd : 0 < d) (prim : IsPrimitiveRoot z d) (eq : delta d = F * phi d) :
    aeval z F * (z*slope d z) = d := by
  have st := Factors.power_der d
  change X * derivative (delta d) = _ at st
  rw [eq,derivative_mul] at st
  have g := congrArg (aeval z) st
  have f : aeval z (phi d) = 0 := (point hd prim).mp (dvd_refl _)
  simp only [map_mul,map_add,map_pow,aeval_X,f,mul_zero,zero_add,prim.pow_eq_one,mul_one] at g
  rw [mul_left_comm,slope]
  simpa using g

theorem slope_live (hd : 0 < d) (prim : IsPrimitiveRoot z d) : slope d z ≠ 0 := by
  obtain ⟨R,e,_⟩ := split_delta hd
  have h := slope_id hd prim e
  intro t
  rw [t,mul_zero,mul_zero] at h
  exact hd.ne' (by exact_mod_cast h.symm)

theorem at_price (hd : 0 < d) (prim : IsPrimitiveRoot z d) (_pc : 0 < D)
    (w : phi d ∣ C (D:ℤ)-F*T) :
    aeval z F * aeval z T = D := by
  have e := (point hd prim).mp w
  rw [map_sub,map_mul,sub_eq_zero,aeval_C] at e
  simpa using e.symm

theorem outside (hd : 0 < d) (prim : IsPrimitiveRoot z d)
    (hs : ∀ i ∈ s, 0 < i ∧ i ≠ d) (μ : ℕ → ℕ) :
    aeval z (fieldP s μ) ≠ 0 := by
  obtain ⟨⟨T,eq⟩,pc⟩ := others hd hs μ
  have h := at_price hd prim pc eq
  intro e
  rw [fieldP] at e
  rw [e,zero_mul] at h
  exact pc.ne' (by exact_mod_cast h.symm)

def beta (d b : ℕ) (F : ℤ[X]) (v : Seq ℂ) (z : ℂ) :=
  entry d v z / (d * (z*slope d z)^b * aeval z F)

end Poles

end
end Shortest.Frequency
