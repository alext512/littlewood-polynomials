import Arithmetic.Pad

/-! Taking real parts after complex interpolation. Multiples of an arbitrary
real modulus project to multiples of the same modulus. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

abbrev rC : ℝ →+* ℂ := Complex.ofRealHom

def project (Q : ℂ[X]) := wordPoly ℝ (Q.natDegree+1) (fun i => (Q.coeff i).re)

def CoeffBound (Q : ℂ[X]) (A : ℝ) := ∀ j, ‖Q.coeff j‖ ≤ A

variable {P A : ℝ[X]} {Q W : ℂ[X]} {c b : ℝ} {d : ℕ}

theorem project_degree (Q : ℂ[X]) : (project Q).natDegree ≤ Q.natDegree := by
  simpa [project] using word_degree (Q.natDegree+1) (fun i => (Q.coeff i).re)

theorem project_coeff (Q : ℂ[X]) (i : ℕ) : (project Q).coeff i = (Q.coeff i).re := by
  by_cases hi : i < Q.natDegree+1
  · rw [project,word_coeff _ hi]
  have he : Q.natDegree < i := by omega
  rw [coeff_eq_zero_of_natDegree_lt ((project_degree Q).trans_lt he),
    coeff_eq_zero_of_natDegree_lt he,Complex.zero_re]

theorem project_sub (Q W : ℂ[X]) : project (Q-W) = project Q - project W := by
  ext i
  simp only [project_coeff,coeff_sub,Complex.sub_re]

theorem project_map (P : ℝ[X]) : project (P.map rC) = P := by
  ext i
  rw [project_coeff,coeff_map]
  rfl

theorem project_mul (P : ℝ[X]) (Q : ℂ[X]) : project (P.map rC * Q) = P * project Q := by
  ext i
  rw [project_coeff,coeff_mul,coeff_mul,Complex.re_sum]
  exact sum_congr rfl fun j _ => by rw [coeff_map,project_coeff]; exact Complex.re_ofReal_mul _ _

theorem project_dvd (h : P.map rC ∣ Q) : P ∣ project Q := by
  obtain ⟨B,rfl⟩ := h
  rw [project_mul]
  exact dvd_mul_right _ _

theorem project_congr (h : P.map rC ∣ Q - A.map rC) : P ∣ project Q - A := by
  simpa only [project_sub,project_map] using project_dvd h

theorem rC_toReal (H : ℤ[X]) : (H.map toReal).map rC = H.map toC := by
  ext i
  simp [toReal,toC,rC]

theorem CoeffBound.project (h : CoeffBound Q c) (i : ℕ) :
    |(Arithmetic.project Q).coeff i| ≤ c := by
  rw [project_coeff]
  exact (Complex.abs_re_le_norm _).trans (h i)

theorem CoeffBound.nonneg (h : CoeffBound Q c) : 0 ≤ c :=
  (norm_nonneg _).trans (h 0)

theorem CoeffBound.mono (h : CoeffBound Q c) (hc : c ≤ b) : CoeffBound Q b :=
  fun i => (h i).trans hc

theorem CoeffBound.add (h : CoeffBound Q c) (hw : CoeffBound W b) :
    CoeffBound (Q+W) (c+b) := by
  intro i
  rw [coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (h i) (hw i))

theorem CoeffBound.sub (h : CoeffBound Q c) (hw : CoeffBound W b) :
    CoeffBound (Q-W) (c+b) := by
  intro i
  rw [coeff_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h i) (hw i))

theorem CoeffBound.scale (h : CoeffBound Q c) (z : ℂ) :
    CoeffBound (C z * Q) (‖z‖ * c) := by
  intro i
  rw [coeff_C_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg z)

theorem CoeffBound.shift (h : CoeffBound Q c) (n : ℕ) : CoeffBound (X^n * Q) c := by
  intro i
  rw [coeff_X_pow_mul']
  split
  · exact h _
  · rw [norm_zero]; exact h.nonneg

theorem CoeffBound.sum {ι : Type} (s : Finset ι) (F : ι → ℂ[X])
    (h : ∀ i ∈ s, CoeffBound (F i) c) : CoeffBound (∑ i ∈ s, F i) (s.card * c) := by
  intro j
  rw [finset_sum_coeff]
  refine (norm_sum_le _ _).trans ?_
  exact le_trans (sum_le_card_nsmul _ _ c (fun i hi => h i hi j)) (by simp)

theorem CoeffBound.eval (h : CoeffBound Q c) (hd : Q.natDegree < d)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖Polynomial.eval z Q‖ ≤ (d:ℝ)*c := by
  conv_lhs => rw [← word_of_coeff (show 0 < d by omega) (show Q.natDegree ≤ d-1 by omega)]
  rw [wordPoly,eval_finset_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ c ?_) (by simp)
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow,hz,one_pow,mul_one]
  exact h i

end
end Arithmetic
