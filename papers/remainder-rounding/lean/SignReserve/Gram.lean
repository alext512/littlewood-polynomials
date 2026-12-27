import SignReserve.Rational

namespace SignReserve
open Finset
noncomputable section

/- Component equations with integer data, including rectangular systems. -/
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : ℕ}

def productRow (A : ι → κ → ℤ) (x : ι → ℝ) (j : κ) :=
  ∑ i, x i * (A i j:ℝ)

def Independent (A : ι → κ → ℤ) : Prop :=
  ∀ c : ι → ℝ, (∀ j, productRow A c j = 0) → ∀ i, c i = 0

def innerZ (v w : κ → ℤ) : ℤ := ∑ k, v k * w k

theorem innerZ_bound {v w : κ → ℤ}
    (hv : ∀ i, |v i| ≤ 2^b) (hw : ∀ i, |w i| ≤ 2^b) :
    |innerZ v w| ≤ 2^(Fintype.card κ + (b+b)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : κ, (2:ℤ)^b * 2^b := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hv i) (hw i) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← pow_add,pow_add _ (Fintype.card κ)]
      exact mul_le_mul_of_nonneg_right (int_two _).le (by positivity)

theorem product_inner (A : ι → κ → ℤ) (c : ι → ℝ) (v : κ → ℤ) :
    ∑ i, c i * (innerZ (A i) v:ℝ) = ∑ j, productRow A c j * (v j:ℝ) := by
  simp only [productRow,innerZ,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem gram_independent {A : ι → κ → ℤ} (ind : Independent A) :
    LinearIndependent ℝ
      (fun i => realMatrix (Matrix.of fun i j => innerZ (A i) (A j)) i) := by
  rw [Fintype.linearIndependent_iff]
  intro c eq
  have orth (i) : ∑ j, productRow A c j * (A i j:ℝ) = 0 := by
    rw [← product_inner]
    have e := congrFun eq i
    rw [sum_apply] at e
    exact e
  have e : ∑ j, productRow A c j * productRow A c j = 0 := by
    calc
      _ = ∑ i, c i * (∑ j, productRow A c j * (A i j:ℝ)) := by
        simp only [Finset.mul_sum]
        rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => c i * (productRow A c j * (A i j:ℝ)))]
        apply sum_congr rfl
        intro j _
        conv_lhs => rhs; unfold productRow
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm ..
      _ = 0 := by simp [orth]
  exact ind c fun j => (Finset.sum_mul_self_eq_zero_iff univ _).mp e j (mem_univ _)

def systemBits (m k b : ℕ) := minorBits m (k+(b+b))

theorem system_short {A : ι → κ → ℤ} {y : κ → ℤ} {c : ι → ℝ} (ind : Independent A)
    (eq : ∀ j, productRow A c j = y j)
    (ha : ∀ i j, |A i j| ≤ 2^b) (hy : ∀ j, |y j| ≤ 2^b) :
    Short (systemBits (Fintype.card ι) (Fintype.card κ) b) c := by
  classical
  refine square_short (Matrix.of fun i j => innerZ (A i) (A j))
    (fun j => innerZ y (A j)) (gram_independent ind) ?_
    (fun i j => innerZ_bound (ha i) (ha j)) (fun j => innerZ_bound hy (ha j))
  intro j
  simp only [Matrix.of_apply,product_inner,eq]
  simp only [innerZ,Int.cast_sum,Int.cast_mul]

theorem Independent.card {A : ι → κ → ℤ} (ind : Independent A) :
    Fintype.card ι ≤ Fintype.card κ := by
  have lin : LinearIndependent ℝ (fun i : ι => fun j => (A i j:ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c eq
    apply ind c
    intro j
    have e := congrFun eq j
    rw [sum_apply] at e
    exact e
  simpa only [Module.finrank_fintype_fun_eq_card] using lin.fintype_card_le_finrank

end
end SignReserve
