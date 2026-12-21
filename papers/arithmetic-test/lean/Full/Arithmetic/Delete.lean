import Arithmetic.Raised
import Arithmetic.Windows

/-! Delete one linear factor. The remainder of the spectral product after
removing *all* copies of this factor divides the averaging polynomial. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d D : ℕ} {M : ℂ[X]} {f p : ℕ → ℕ} {z : ℂ}

def others (D d : ℕ) (f : ℕ → ℕ) :=
  ∏ i ∈ (Icc 1 D).erase d, cyclotomic i ℂ ^ f i

def exceptRoot (d : ℕ) (z : ℂ) :=
  ∏ w ∈ (primitiveRoots d ℂ).erase z, (X-C w)

def side (D d : ℕ) (f : ℕ → ℕ) (z : ℂ) :=
  exceptRoot d z ^ f d * others D d f

def deleted (D d : ℕ) (f : ℕ → ℕ) (z : ℂ) :=
  (X-C z)^(f d-1) * side D d f z

theorem exceptRoot_eq (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    (X-C z) * exceptRoot d z = cyclotomic d ℂ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz]
  exact mul_prod_erase _ (fun w => X-C w) ((mem_primitiveRoots hd).mpr hz)

theorem layers_at (hd : d ∈ Icc 1 D) (f : ℕ → ℕ) :
    (layers D f).map toC = cyclotomic d ℂ ^ f d * others D d f := by
  simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
  exact (mul_prod_erase _ (fun i => cyclotomic i ℂ ^ f i) hd).symm

theorem layers_side (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d) (f : ℕ → ℕ) :
    (layers D f).map toC = (X-C z)^f d * side D d f z := by
  rw [layers_at hd,← exceptRoot_eq (mem_Icc.mp hd).1 hz,mul_pow,mul_assoc,side]

theorem layers_deleted (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d) (hf : 0 < f d) :
    (X-C z) * deleted D d f z = (layers D f).map toC := by
  rw [layers_side hd hz,deleted,← mul_assoc,← pow_succ',Nat.sub_add_cancel hf]

theorem others_dvd (h : ∀ i ∈ Icc 1 D, p i ≤ f i) :
    others D d p ∣ others D d f := by
  apply prod_dvd_prod_of_dvd
  intro i hi
  exact pow_dvd_pow _ (h i (mem_of_mem_erase hi))

theorem deleted_contains (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (h : ∀ i ∈ Icc 1 D, p i ≤ f i) (hs : p d < f d) :
    (layers D p).map toC ∣ deleted D d f z := by
  rw [layers_side hd hz,deleted,side,side]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (mul_dvd_mul (pow_dvd_pow _ hs.le) (others_dvd h))

theorem exceptRoot_dvd (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    exceptRoot d z ∣ window z (d*d) := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij))
  · intro w hw
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    exact dvd_iff_isRoot.mpr (window_orthogonal hd hz ((mem_primitiveRoots hd).mp hw') hne)

theorem side_dvd (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (hf : ∀ i ∈ Icc 1 D, f i ≤ D) : side D d f z ∣ packet z d D D := by
  have hd0 := (mem_Icc.mp hd).1
  rw [packet,← mul_prod_erase _ _ hd,side]
  refine mul_dvd_mul ((pow_dvd_pow_of_dvd (exceptRoot_dvd hd0 hz) _).trans
    (pow_dvd_pow _ (hf d hd))) ?_
  apply prod_dvd_prod_of_dvd
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  have hw := window_cyclo hd0 hz (mem_Icc.mp he).1 (Ne.symm hne)
  exact (pow_dvd_pow_of_dvd hw _).trans (pow_dvd_pow _ (hf e he))

theorem side_ne (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (hf : ∀ i ∈ Icc 1 D, f i ≤ D) : eval z (side D d f z) ≠ 0 := by
  intro h
  have he : eval z (packet z d D D) = 0 := IsRoot.dvd h (side_dvd hd hz hf)
  rw [packet_at (mem_Icc.mp hd).1 hz] at he
  exact one_ne_zero he

theorem not_dvd_deleted (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (hf : ∀ i ∈ Icc 1 D, f i ≤ D) (hp : 0 < f d) (hm : M ≠ 0)
    (he : f d = rootMultiplicity z M) : ¬ M ∣ deleted D d f z := by
  intro h
  have hh := ((le_rootMultiplicity_iff hm).mp he.le).trans h
  rw [deleted,show (X-C z)^f d = (X-C z)^(f d-1)*(X-C z) by
    rw [← pow_succ,Nat.sub_add_cancel hp],mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))] at hh
  exact side_ne hd hz hf (dvd_iff_isRoot.mp hh)

end
end Arithmetic
