import LocalXII.Heights
import LocalXII.AdviceSize

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem choose_low (i j : ℕ) : (i.choose j:ℝ) ≤ (2:ℝ)^i := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · cases j <;> simp
  exact_mod_cast (Nat.choose_le_two_pow i j p).le

theorem Height.hasse (a : Height b A) (d : A.natDegree ≤ D) (j : ℕ) :
    Height (D+b) (hasseDeriv j A) := by
  intro i
  rw [hasseDeriv_coeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((i+j).choose j:ℝ))]
  by_cases h : i+j ≤ D
  · rw [pow_add]
    exact mul_le_mul ((choose_low _ _).trans (cheaper h)) (a _) (abs_nonneg _) (by positivity)
  rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt (lt_of_not_ge h)),abs_zero,mul_zero]
  positivity

structure Circle (D : ℕ) (P : ℤ[X]) : Prop where
  monic : P.Monic
  unit : UnitRoots (P.map toC)
  size : P.natDegree ≤ D

theorem products (m : ℕ → ℕ) (sz : (layers D m).natDegree ≤ D) : Circle D (layers D m) := by
  refine ⟨layers_monic _ _,?_,sz⟩
  rw [layers,Polynomial.map_prod]
  exact UnitRoots.prod _ _ fun t ht => by
    rw [Polynomial.map_pow,map_cyclotomic]
    exact (unit_cyclo (mem_Icc.mp ht).1).pow _

theorem cycle (hs : s ∈ Icc 1 D) : Circle D (cyclotomic s ℤ) := by
  refine ⟨cyclotomic.monic _ _,?_,?_⟩
  · rw [map_cyclotomic]; exact unit_cyclo (mem_Icc.mp hs).1
  · rw [natDegree_cyclotomic]; exact (Nat.totient_le _).trans (mem_Icc.mp hs).2

theorem Circle.bits (h : Circle D P) : Bits D P := by
  rw [bits_iff]
  intro i
  have b := unit_coeff_choose (h.monic.map toC) h.unit i
  rw [h.monic.natDegree_map,coeff_map] at b
  have t := b.trans ((choose_low _ _).trans (cheaper h.size))
  change ‖((P.coeff i:ℤ):ℂ)‖ ≤ _ at t
  rw [Complex.norm_intCast] at t
  exact_mod_cast t

end Cost

end
end LocalXII
