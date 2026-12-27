import LocalXII.NetMass

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {l : ℕ} {a : ℝ} {Y : Fin l → RV r} {v : RV r}
def mix (Y : Fin l → RV r) : RV l →ₗ[ℝ] RV r where
  toFun c := ∑ i, c i • Y i
  map_add' c u := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' b u := by simp only [Pi.smul_apply,smul_sum,smul_assoc,RingHom.id_apply]

theorem extremes (i : Fin l) (ha : |x| ≤ a) : x • Y i ∈ mix Y '' (mass l a) := by
  refine ⟨Pi.single i x,?_,?_⟩
  · simpa [mass,Pi.single_apply,apply_ite abs] using ha
  · simp [mix,Pi.single_apply,ite_smul]

theorem from_dual (ha : 0 < a)
    (cap : ∀ f : RV r →ₗ[ℝ] ℝ, ∀ b : ℝ, 0 ≤ b → (∀ j, |f (Y j)| ≤ b) → |f v| ≤ a*b) :
    ∃ c ∈ mass l a, ∑ i, c i • Y i = v := by
  change v ∈ mix Y '' mass l a
  by_contra hn
  obtain ⟨f,b,hb,hv⟩ := geometric_hahn_banach_closed_point
    ((mass_convex l a).linear_image (mix Y))
    ((mass_compact l a).image (mix Y).continuous_of_finiteDimensional).isClosed hn
  have nb : 0 < b := by
    have e := hb _ (Set.mem_image_of_mem (mix Y)
      (show (0:RV l) ∈ mass l a by simpa [mass] using ha.le))
    simpa using e
  have h (j : Fin l) : |f (Y j)| ≤ b/a := by
    have lo := hb _ (extremes (Y:=Y) (x:=-a) j (by rw [abs_neg,abs_of_pos ha]))
    have up := hb _ (extremes (Y:=Y) (x:=a) j (abs_of_pos ha).le)
    rw [map_smul,smul_eq_mul] at lo up
    rw [le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul]
    exact abs_le.mpr ⟨by linarith,up.le⟩
  have e : |f v| ≤ a * (b/a) := cap f.toLinearMap (b/a) (by positivity) h
  rw [mul_div_cancel₀ _ ha.ne'] at e
  exact not_le.mpr hv ((le_abs_self _).trans e)

end Sampling

end
end LocalXII
