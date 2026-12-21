import Arithmetic.Triangular
import Arithmetic.Difference
import Arithmetic.Resultant

/-! The leading coefficient formula and conjugacy at every active order. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D d : ℕ} {f p : ℕ → ℕ} {v : ℕ → ℂ} {c : Coeffs D f} {g : ℕ → ℤ}
variable {t : Root D} {z : ℂ}

def beta (c : Coeffs D f) (t : Root D) :=
  ((f t.1 - 1).factorial:ℂ) * (component c t).coeff (f t.1-1)

theorem Expanded.top (hc : Expanded v c) (ht : 0 < f t.1) :
    drive (deleted D t.1 f (rate t)) v 0 =
      rate t^(f t.1-1) * beta c t * eval (rate t) (side D t.1 f (rate t)) := by
  let i : Fin (f t.1) := ⟨f t.1-1,by omega⟩
  change drive (isolate f t i) v 0 = _
  rw [hc.filtered,sum_eq_single_of_mem i (mem_univ i)]
  · rw [isolate,diagonal (rate_ne t),beta,show f t.1.val - 1 = i.val from rfl,component_coeff]
    ring
  · intro j _ hj
    have hh : j.val < i.val := by
      have h := Fin.val_ne_of_ne hj
      have := j.isLt
      dsimp [i] at *
      omega
    rw [below t f hh,mul_zero]

theorem derivative_value (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    eval z (derivative (cyclotomic d ℂ)) = eval z (exceptRoot d z) := by
  rw [← exceptRoot_eq hd hz,derivative_mul,derivative_X_sub_C]
  simp

theorem Expanded.twenty (hc : Expanded v c) (ht : 0 < f t.1) :
    drive (deleted D t.1 f (rate t)) v 0 =
      rate t^(f t.1-1) * beta c t *
      eval (rate t) (derivative (cyclotomic t.1 ℂ)) ^ f t.1 *
        ∏ e ∈ (Icc 1 D).erase t.1.val, eval (rate t) (cyclotomic e ℂ) ^ f e := by
  rw [hc.top ht,derivative_value (mem_Icc.mp t.1.property).1 (primitive t)]
  simp only [side,eval_mul,eval_pow,others,eval_prod,mul_assoc]

theorem detected (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hs : p d < f d)
    (hz : IsPrimitiveRoot z d) :
    drive (deleted D d f z) (intSeq g) 0 ≠ 0 := by
  have hp := h.lower hd hs
  have hn := ne_of_gt (zero_lt_one.trans_le hp)
  exact norm_ne_zero_iff.mp ((prod_ne_zero_iff.mp hn) z
    ((mem_primitiveRoots (mem_Icc.mp hd).1).mpr hz))

theorem algebraic_integer (hd : d ∈ Icc 1 D) (hz : IsPrimitiveRoot z d)
    (hf : 0 < f d) (g : ℕ → ℤ) :
    IsIntegral ℤ (drive (deleted D d f z) (intSeq g) 0) := by
  rw [← trace_eq (layers_deleted hd hz hf)]
  exact integral_value (hz.isIntegral (mem_Icc.mp hd).1) _

theorem Expanded.beta_ne (hc : Expanded (intSeq g) c) (h : Chain D p f g)
    (ht : p t.1 < f t.1) : beta c t ≠ 0 := by
  intro he
  have hn := detected h t.1.property ht (primitive t)
  rw [hc.top ((Nat.zero_le _).trans_lt ht),he,mul_zero,zero_mul] at hn
  exact hn rfl

theorem Expanded.active (hc : Expanded (intSeq g) c) (h : Chain D p f g)
    (ht : p t.1 < f t.1) :
    (component c t).degree = ↑(f t.1 - 1) := by
  have he := hc.beta_ne h ht
  have hn := right_ne_zero_of_mul (show
    ((f t.1 - 1).factorial:ℂ) * (component c t).coeff (f t.1-1) ≠ 0 from he)
  have hp : component c t ≠ 0 := by intro hh; rw [hh,coeff_zero] at hn; contradiction
  have h' := component_lt c t
  rw [degree_eq_natDegree hp] at h'
  have hl : (component c t).natDegree < f t.1 := WithBot.coe_lt_coe.mp h'
  exact le_antisymm (degree_le_of_natDegree_le (by exact Nat.le_sub_one_of_lt hl))
    (le_degree_of_ne_zero hn)

theorem derivative_divides (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    ∃ x : ℂ, IsIntegral ℤ x ∧ eval z (derivative (cyclotomic d ℂ)) * x = d * z^(d-1) := by
  obtain ⟨Q,hQ⟩ := cyclotomic.dvd_X_pow_sub_one d ℤ
  refine ⟨aeval z Q,integral_value (hz.isIntegral hd) Q,?_⟩
  have he : exceptRoot d z * Q.map toC = slope z d := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero z)
    rw [← mul_assoc,exceptRoot_eq hd hz,← map_cyclotomic d toC,← Polynomial.map_mul,
      ← hQ,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
      slope_mul,hz.pow_eq_one,_root_.map_one]
  rw [derivative_value hd hz,← eval_toC,← eval_mul,he,slope_eval]

end
end Arithmetic.Harmonic
