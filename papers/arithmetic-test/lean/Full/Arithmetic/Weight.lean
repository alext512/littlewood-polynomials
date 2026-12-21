import Arithmetic.Fourier
import Arithmetic.Words

/-! Conversion from positive mass to word counts. A reflection constraint
determines the second half from the first and costs exponentially little
mass under independent signs with a uniform margin. -/
namespace Arithmetic.Fourier
open Finset Biased
noncomputable section

variable {m b k L : ℕ} {w : Bias m} {δ : ℝ} {S T : Finset (Sample m)}

theorem tilt_le {x : ℝ} (h : |x| ≤ 1 - δ) (a : Bool) : tilt x a ≤ Real.exp (-δ/2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have := abs_le.mp h
  cases a <;> simp only [tilt,sign,Bool.false_eq_true,ite_false,ite_true,Int.cast_one,Int.cast_neg] <;> linarith

theorem single_le (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1 - δ) (f : Sample m) :
    weight w f ≤ Real.exp (-δ/2 * m) := by
  have hw' : bounded w := fun i => (hw i).trans (sub_le_self _ hδ)
  rw [mul_comm,Real.exp_nat_mul]
  simpa only [weight,prod_const,card_univ,Fintype.card_fin] using
    (prod_le_prod (s := (univ : Finset (Fin m))) (fun i _ => tilt_nonneg (hw' i) (f i))
      (fun i _ => tilt_le (hw i) (f i)))

theorem mass_of_inj {v : Bias b} (hv : bounded v) (f : Sample m → Sample b)
    (hi : Set.InjOn f (S : Set (Sample m))) :
    ∑ x ∈ S, weight v (f x) ≤ 1 := by
  rw [← sum_image hi,← weight_sum v]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => weight_nonneg hv x)

theorem mass_of_half {w : Bias (b+b)} {S : Finset (Sample (b+b))}
    (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1-δ)
    (hi : Set.InjOn (fun f i => f (Fin.castAdd b i)) (S : Set (Sample (b+b)))) :
    ∑ f ∈ S, weight w f ≤ Real.exp (-δ/2 * b) := by
  let v : Bias b := fun i => w (Fin.castAdd b i)
  let v' : Bias b := fun i => w (Fin.natAdd b i)
  let π : Sample (b+b) → Sample b := fun f i => f (Fin.castAdd b i)
  have hv : bounded v := fun i => (hw _).trans (sub_le_self _ hδ)
  calc
    _ ≤ ∑ f ∈ S, weight v (π f) * Real.exp (-δ/2*b) := by
      apply sum_le_sum
      intro f _
      rw [weight,Fin.prod_univ_add]
      exact mul_le_mul_of_nonneg_left (single_le (w := v') hδ (fun i => hw _)
        (fun i => f (Fin.natAdd b i))) (weight_nonneg hv (π f))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (mass_of_inj hv π hi)

theorem mirror_half_inj {n : ℕ} (f g : Bits (n+n))
    (hf : Mirror (n+n) k (signs f)) (hg : Mirror (n+n) k (signs g))
    (he : (fun i : Fin n => f (Fin.castAdd n i)) = fun i => g (Fin.castAdd n i)) : f = g := by
  have eq : ∀ i < n, signs f i = signs g i := by
    intro i hi
    have e := congrFun he ⟨i,hi⟩
    simp only [signs,dif_pos (show i < n+n by omega)]
    exact congrArg (fun b : Bool => if b then (1:ℤ) else -1) e
  apply signs_eq
  intro i hi
  by_cases h : i < n
  · exact eq i h
  let j := n+n-1-i
  have hj : j < n := by unfold j; omega
  have hj' : j < n+n := by omega
  rw [show i = n+n-1-j by unfold j; omega,hf j hj',hg j hj',eq j hj]

theorem mirror_mass {w : Bias (b+b)} (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1-δ)
    (S : Finset (Bits (b+b))) (h : ∀ f ∈ S, Mirror (b+b) k (signs f)) :
    ∑ f ∈ S, weight w f ≤ Real.exp (-δ/2 * b) :=
  mass_of_half hδ hw fun f hf g hg e => mirror_half_inj f g (h f hf) (h g hg) e

theorem count_transfer {q : ℝ} (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1 - δ)
    (hs : q ≤ ∑ f ∈ S, weight w f) (ht : ∑ f ∈ S \ T, weight w f ≤ q/2) :
    q/2 ≤ (T.card : ℝ) * Real.exp (-δ/2 * m) := by
  have hw' : bounded w := fun i => (hw i).trans (sub_le_self _ hδ)
  have hu : ∑ f ∈ S, weight w f ≤ (∑ f ∈ S \ T, weight w f) + ∑ f ∈ T, weight w f := by
    rw [← sum_union (sdiff_disjoint : Disjoint (S \ T) T)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      by_cases h : i ∈ T
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    · exact fun f _ _ => weight_nonneg hw' f
  calc
    _ ≤ ∑ f ∈ T, weight w f := by linarith
    _ ≤ ∑ _f ∈ T, Real.exp (-δ/2 * m) := sum_le_sum fun f _ => single_le hδ hw f
    _ = _ := by simp

end
end Arithmetic.Fourier
