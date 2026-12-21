import Arithmetic.CircleCoeff

/-! First and second differences on the unit interval, with polynomial
costs in the degree and no external polynomial inequality. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def smoothCost (k : ℕ) := 4 * (2*(k:ℝ)+1) * ((k:ℝ)+1)^2
def OnUnit (P : ℂ[X]) (S : ℝ) : Prop := ∀ t ∈ Set.Icc (0:ℝ) 1, ‖eval (t:ℂ) P‖ ≤ S

variable {P : ℂ[X]} {z : ℂ} {i k : ℕ} {S x y h r : ℝ}

theorem smoothCost_pos (k : ℕ) : 0 < smoothCost k := by unfold smoothCost; positivity

theorem OnUnit.nonneg (h : OnUnit P S) : 0 ≤ S :=
  (norm_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩)

theorem OnUnit.coeff (h : OnUnit P S) (hp : P.natDegree ≤ k) (hi : i < 2*k+1) :
    ‖(circlePoly P k).coeff i‖ ≤ S := by
  apply circle_coeff (circle_degree _ _) hi
  intro z hz
  obtain ⟨x,hx,he⟩ := arc_mem hz
  rw [circle_eval hp (unit_ne hz),norm_mul,norm_pow,hz,one_pow,mul_one,he]
  exact h x hx

theorem paired_expansion (hp : P.natDegree ≤ k) (hz : ‖z‖ = 1) :
    2 * eval (arc z) P =
      ∑ i ∈ range (2*k+1), (circlePoly P k).coeff i * pairWave z i k := by
  let A := circlePoly P k
  have he (w : ℂ) (hw : w ≠ 0) : eval (arc w) P =
      ∑ i ∈ range (2*k+1), A.coeff i * (w^i/w^k) := by
    have hg : eval w A = ∑ i ∈ range (2*k+1), A.coeff i * w^i := by
      conv_lhs => rw [← word_of_coeff (Nat.succ_pos (2*k)) (show A.natDegree ≤ 2*k+1-1 by
        have hq : A.natDegree < 2*k+1 := circle_degree _ _; omega)]
      simp only [wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    rw [show A = circlePoly P k from rfl,circle_eval hp hw] at hg
    simp only [← mul_div_assoc,← Finset.sum_div]
    exact (eq_div_iff (pow_ne_zero _ hw)).mpr hg
  have ha : arc z⁻¹ = arc z := by rw [arc,arc,inv_inv]; ring
  simp only [pairWave,mul_add,sum_add_distrib]
  exact (two_mul _).trans (congrArg₂ (·+·) (he z (unit_ne hz))
    ((congrArg (fun t => eval t P) ha.symm).trans (he _ (inv_ne_zero (unit_ne hz)))))

theorem OnUnit.lip (h : OnUnit P S) (hp : P.natDegree ≤ k)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖eval (x:ℂ) P - eval (y:ℂ) P‖ ≤ smoothCost k * S * |x-y| := by
  obtain ⟨z,hz,hzx⟩ := arc_onto hx
  obtain ⟨w,hw,hwy⟩ := arc_onto hy
  have hb (i : ℕ) (hi : i ∈ range (2*k+1)) :
      ‖(circlePoly P k).coeff i * (pairWave z i k - pairWave w i k)‖ ≤
        S * (4 * (k:ℝ)^2 * |x-y|) := by
    have ht := pairWave_lip hz hw (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [hzx,hwy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
    rw [norm_mul]
    exact mul_le_mul (h.coeff hp (mem_range.mp hi)) ht (norm_nonneg _) h.nonneg
  have he := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hb)
  simp only [mul_sub,sum_sub_distrib,card_range,nsmul_eq_mul] at he
  rw [← paired_expansion hp hz,← paired_expansion hp hw,hzx,hwy,← mul_sub,norm_mul,
    Complex.norm_ofNat] at he
  push_cast at he
  have h0 := h.nonneg
  have ht : (2*(k:ℝ)+1)*S*|x-y| *4*(k:ℝ)^2 ≤ (2*(k:ℝ)+1)*S*|x-y| *4*((k:ℝ)+1)^2 := by gcongr; linarith
  unfold smoothCost
  linarith [norm_nonneg (eval (x:ℂ) P - eval (y:ℂ) P)]

def rescale (P : ℂ[X]) (r : ℝ) := P.comp (C (r:ℂ) * X)

theorem rescale_eval (P : ℂ[X]) (r x : ℝ) :
    eval (x:ℂ) (rescale P r) = eval ((r*x:ℝ):ℂ) P := by
  rw [rescale,eval_comp,eval_mul,eval_C,eval_X,Complex.ofReal_mul]

theorem rescale_degree (P : ℂ[X]) (r : ℝ) : (rescale P r).natDegree ≤ P.natDegree := by
  rw [rescale,natDegree_comp]
  exact mul_le_of_le_one_right (Nat.zero_le _) (natDegree_mul_le.trans (by simp))

theorem OnUnit.delta (hu : OnUnit P S) (hp : P.natDegree ≤ k)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hx : h ≤ x) (hx' : x+h ≤ 1) :
    ‖(eval ((x+h:ℝ):ℂ) P - eval (x:ℂ) P) - (eval (x:ℂ) P - eval ((x-h:ℝ):ℂ) P)‖ ≤
      2 * smoothCost k ^ 2 * S * h ^ 2 := by
  let A := P.comp (X+C (h:ℂ)) - P
  let Q := rescale A (1-h)
  have he (t : ℝ) : eval (t:ℂ) Q =
      eval (((1-h)*t+h:ℝ):ℂ) P - eval (((1-h)*t:ℝ):ℂ) P := by
    rw [show Q = rescale A (1-h) from rfl,rescale_eval,show A = P.comp (X+C (h:ℂ)) - P from rfl,eval_sub,
      eval_comp,eval_add,eval_X,eval_C,Complex.ofReal_add]
  have hQ : Q.natDegree ≤ k := by
    apply (rescale_degree _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le _ hp
    rw [natDegree_comp]
    exact (mul_le_of_le_one_right (Nat.zero_le _) ((natDegree_add_le _ _).trans (by simp))).trans hp
  have hq : OnUnit Q (smoothCost k * S * h) := by
    intro t ht
    have h0 : 0 ≤ (1-h)*t := mul_nonneg (by linarith) ht.1
    have h1 := mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ 1-h)
    rw [he]
    simpa only [add_sub_cancel_left,abs_of_nonneg hh] using
      hu.lip hp (show (1-h)*t+h ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
        (show (1-h)*t ∈ Set.Icc (0:ℝ) 1 from ⟨h0,by linarith⟩)
  have h0 : 0 < 1-h := by linarith
  have hb := hq.lip hQ (show x/(1-h) ∈ Set.Icc (0:ℝ) 1 from
    ⟨div_nonneg (by linarith) h0.le,(div_le_one h0).mpr (by linarith)⟩)
    (show (x-h)/(1-h) ∈ Set.Icc (0:ℝ) 1 from
    ⟨div_nonneg (by linarith) h0.le,(div_le_one h0).mpr (by linarith)⟩)
  rw [he,he,mul_div_cancel₀ _ h0.ne',mul_div_cancel₀ _ h0.ne',sub_add_cancel,← sub_div,
    sub_sub_cancel,abs_of_nonneg (div_nonneg hh h0.le)] at hb
  have ht : h / (1-h) ≤ 2*h := (div_le_iff₀ h0).mpr (by nlinarith)
  have hS := hu.nonneg
  have hC := smoothCost_pos k
  exact hb.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))

end
end Arithmetic
