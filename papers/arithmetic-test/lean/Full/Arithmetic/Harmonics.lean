import Arithmetic.Eigen
import Arithmetic.Oscillating
import Arithmetic.Roster
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Spectral expansion on all nonnegative indices at once. The space of
linear forms on polynomials can be infinite-dimensional. The list of
forms determining the recurrence is finite. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

abbrev Root (D : ℕ) := Σ d : ↥(Icc 1 D), ↥(primitiveRoots d.val ℂ)
abbrev Mode (D : ℕ) (f : ℕ → ℕ) := Σ t : Root D, Fin (f t.1)
abbrev Coeffs (D : ℕ) (f : ℕ → ℕ) := (t : Root D) → Fin (f t.1) → ℂ

variable {D d : ℕ} {f : ℕ → ℕ} {v : ℕ → ℂ} {g : ℕ → ℤ}

def rate (t : Root D) := t.2.val

theorem primitive (t : Root D) : IsPrimitiveRoot (rate t) t.1.val :=
  (mem_primitiveRoots (mem_Icc.mp t.1.property).1).mp t.2.property

theorem rate_ne (t : Root D) : rate t ≠ 0 :=
  (primitive t).ne_zero (Nat.ne_of_gt (mem_Icc.mp t.1.property).1)

theorem rate_inj (D : ℕ) : Function.Injective (rate (D := D)) := by
  rintro ⟨d,z⟩ ⟨e,w⟩ h
  have he : d.val = e.val := by rw [(primitive ⟨d,z⟩).eq_orderOf,h,← (primitive ⟨e,w⟩).eq_orderOf]
  obtain rfl := Subtype.ext he
  exact congrArg (Sigma.mk d) (Subtype.ext h)

def form (v : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := drive P v 0
  map_add' P Q := by rw [drive_add]; rfl
  map_smul' c P := by rw [← C_mul',drive_mul,drive_C]; rfl

def Expanded (v : ℕ → ℂ) (c : Coeffs D f) : Prop :=
  ∀ P : ℂ[X], drive P v 0 =
    ∑ t : Root D, ∑ i : Fin (f t.1), c t i * pair P (rate t) i

theorem decompose (h : drive ((layers D f).map toC) v = 0) :
    ∃ c : Coeffs D f, Expanded v c := by
  let L : Mode D f → ℂ[X] →ₗ[ℂ] ℂ := fun t => form (oscillation (rate t.1) t.2)
  have he : ⨅ t, LinearMap.ker (L t) ≤ LinearMap.ker (form v) := by
    intro P hP
    have hd : (layers D f).map toC ∣ P := by
      simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
      apply prod_dvd_of_coprime
      · exact fun _ _ _ _ hne => (cycloC_coprime hne).pow
      · intro d hd
        have hp : 0 < d := (mem_Icc.mp hd).1
        apply (cycloC_pair hp _ _).mpr
        intro z hz i hi
        let t : Mode D f := ⟨⟨⟨d,hd⟩,⟨z,(mem_primitiveRoots hp).mpr hz⟩⟩,⟨i,hi⟩⟩
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hP t)
    exact LinearMap.mem_ker.mpr (congrFun (drive_kill hd h) 0)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker he)
  refine ⟨fun t i => c ⟨t,i⟩,fun P => ?_⟩
  have e := LinearMap.congr_fun hc P
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at e
  rw [Fintype.sum_sigma] at e
  exact e.symm

variable {c : Coeffs D f}

def component (c : Coeffs D f) (t : Root D) : ℂ[X] :=
  ∑ i : Fin (f t.1), C (c t i) * X^i.val

theorem component_coeff (c : Coeffs D f) (t : Root D) (i : Fin (f t.1)) :
    (component c t).coeff i = c t i := by
  simp [component,finset_sum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]

theorem component_lt (c : Coeffs D f) (t : Root D) :
    (component c t).degree < (f t.1:WithBot ℕ) := by
  apply degree_sum_le _ _ |>.trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (f t.1))).mpr
  intro i _
  exact (degree_C_mul_X_pow_le i.val _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

theorem Expanded.values (hc : Expanded v c) (j : ℕ) :
    v j = ∑ t : Root D, rate t ^ j * eval (j:ℂ) (component c t) := by
  have he := hc (X^j)
  rw [drive_Xpow,zero_add] at he
  rw [he]
  apply sum_congr rfl
  intro t _
  rw [component,eval_finset_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pair,drive_Xpow,zero_add,oscillation,eval_mul,eval_C,eval_pow,eval_X]
  ring

end
end Arithmetic.Harmonic
