import Arithmetic.Compatible
import Arithmetic.MomentData

/-! Polynomial coordinates on the translated grid y = (j+1)/N.
This includes (47) and the orthonormal version, even for an unreduced target. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

def translated (n : ℕ) (P : ℝ[X]) := P.comp (C (n:ℝ)⁻¹ * (X+1))

def datum (n : ℕ) (P : ℝ[X]) (F : ℂ[X]) (z : ℂ) : ℂ :=
  (∑ i ∈ range (P.natDegree+1), ((translated n P).coeff i:ℂ) * pair F z i) / n

variable {m n k b i r : ℕ} {u : ℕ → ℂ} {z : ℂ} {P : ℝ[X]} {A B : ℂ[X]}

theorem translated_eval (n t : ℕ) (P : ℝ[X]) :
    eval (t:ℝ) (translated n P) = eval (point n (t+1)) P := by
  rw [translated,eval_comp,eval_mul,eval_C,eval_add,eval_X,eval_one,point,Nat.cast_succ,
    div_eq_mul_inv,mul_comm]

theorem translated_degree (hn : 0 < n) (P : ℝ[X]) :
    (translated n P).natDegree = P.natDegree := by
  rw [translated,natDegree_comp,natDegree_C_mul (by positivity),
    show (X+1:ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1:ℝ),mul_one]

theorem translated_coeff (hn : 0 < n) (hP : P ≠ 0) :
    (translated n P).coeff P.natDegree ≠ 0 := by
  have ht : translated n P ≠ 0 := by
    intro he
    have hh := translated_degree hn P
    rw [he,natDegree_zero] at hh
    have hp := eq_C_of_natDegree_eq_zero hh.symm
    rw [translated,hp,C_comp] at he
    exact hP (hp.trans he)
  simpa only [leadingCoeff,translated_degree hn] using leadingCoeff_ne_zero.mpr ht

theorem datum_word (hn : 0 < n) (P : ℝ[X]) (u : ℕ → ℂ) (z : ℂ) :
    datum n P (wordPoly ℂ n u) z =
      (∑ t ∈ range n, u t * (z^t * ((eval (point n (t+1)) P : ℝ):ℂ))) / n := by
  rw [datum]
  congr 1
  simp only [← translated_eval]
  simp only [eval_eq_sum_range,translated_degree hn,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,mul_sum,pair_word]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem datum_triangular (hn : 0 < n) {R : ℕ → ℝ[X]}
    (hr : ∀ i, (R i).natDegree = i) (h0 : ∀ i, R i ≠ 0) :
    (∀ i < b, datum n (R i) A z = datum n (R i) B z) ↔
      (∀ i < b, pair A z i = pair B z i) := by
  constructor
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he := h i hi
      have hh := translated_coeff hn (h0 i)
      rw [hr] at hh
      have ht : ((translated n (R i)).coeff i:ℂ) ≠ 0 := by exact_mod_cast hh
      rw [datum,datum,div_left_inj' (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),hr,Finset.sum_range_succ,
        Finset.sum_range_succ (fun j => ((translated n (R i)).coeff j:ℂ)*pair B z j)] at he
      have he' : (∑ j ∈ range i, ((translated n (R i)).coeff j:ℂ)*pair A z j) =
          ∑ j ∈ range i, ((translated n (R i)).coeff j:ℂ)*pair B z j := by
        exact sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi)]
      rw [he',add_right_inj,mul_right_inj' ht] at he
      exact he
  · intro h i hi
    rw [datum,datum,hr]
    congr 1
    exact sum_congr rfl fun j hj => by rw [h _ (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hi)]

theorem datum_normalized (hn : 0 < n) (i : ℕ) (u : ℕ → ℂ) (z : ℂ) :
    datum n (L i) (wordPoly ℂ n u) z = normalized n u z i :=
  datum_word hn _ _ _

theorem datum_conj (n : ℕ) (P : ℝ[X]) (F : ℝ[X]) (z : ℂ) :
    datum n P (F.map rC) (conj z) = conj (datum n P (F.map rC) z) := by
  let t := F.natDegree+1
  have he : wordPoly ℂ t (F.map rC).coeff = F.map rC :=
    word_of_coeff (Nat.succ_pos _) (natDegree_map_le.trans (by unfold t; omega))
  rw [← he,datum]
  simp only [datum,pair_word,coeff_map,map_div₀,map_natCast,_root_.map_sum,_root_.map_mul,
    _root_.map_pow,Complex.conj_ofReal,rC,Complex.ofRealHom_eq_coe]

end
end Arithmetic.Legendre
