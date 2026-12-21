import Sw.TintData

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e : ℕ} {F G : ℤ[X]} {y : Word}

def Peak (H : ℤ[X]) (k : ℤ) := ∀ j, |H.coeff j| ≤ k

def Average (H : ℤ[X]) := 0 < H.eval 1 ∧
  ∀ (F : ℤ[X]) (k : ℤ), 0 ≤ k → Peak F k → Peak (H*F) (H.eval 1*k)

theorem Average.one : Average 1 := by
  refine ⟨by simp,fun F k _ h => ?_⟩
  simpa using h

theorem Average.mul (a : Average F) (c : Average G) : Average (F*G) := by
  refine ⟨by rw [eval_mul]; exact mul_pos a.1 c.1,fun H k hk h => ?_⟩
  rw [eval_mul,mul_assoc,mul_assoc]
  exact a.2 _ _ (mul_nonneg c.1.le hk) (c.2 _ _ hk h)

theorem Average.pow (a : Average F) (b : ℕ) : Average (F^b) := by
  induction b with
  | zero => rw [pow_zero]; exact .one
  | succ b ih => rw [pow_succ]; exact ih.mul a

theorem Average.prod {ι : Type*} {f : ι → ℤ[X]} {I : Finset ι}
    (h : ∀ i ∈ I, Average (f i)) : Average (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty]; exact .one
  | @insert a I hn ih =>
    rw [prod_insert hn]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem layer_eval (d m : ℕ) : (layer d m).eval 1 = d := by
  simp [layer,eval_finset_sum]

theorem Peak.slide {k : ℤ} (h : Peak F k) (p : 0 ≤ k) (m : ℕ) :
    Peak (X^m*F) k := by
  intro i
  rw [coeff_X_pow_mul']
  split
  next => exact h _
  next => rwa [abs_zero]

theorem Peak.diff {k : ℤ} (h : Peak F k) (p : 0 ≤ k) (m b : ℕ) :
    Peak ((X^m-1)^b*F) (2^b*k) := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [pow_succ',mul_assoc,sub_mul,one_mul,pow_succ',mul_assoc,two_mul]
    intro i
    rw [coeff_sub]
    exact (abs_sub _ _).trans (add_le_add (ih.slide (by positivity) m i) (ih i))

theorem Average.layer (hd : 0 < d) (m : ℕ) : Average (Shortest.layer d m) := by
  refine ⟨by rw [layer_eval]; exact_mod_cast hd,?_⟩
  intro F k hk h i
  rw [layer_eval,Shortest.layer,sum_mul,finset_sum_coeff]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have g : (∑ _ ∈ range d, k) = (d:ℤ)*k := by rw [sum_const,card_range,nsmul_eq_mul]
  exact (sum_le_sum (s:=range d) fun j _ => h.slide hk (m*j) i).trans g.le

theorem flat (d : ℕ) : Peak (layer d 1) 1 := by
  intro i
  by_cases h : i < d
  · have eq : layer d 1 = poly d (fun _ => 1) := by simp [layer,poly,Obstruction.polynomial]
    rw [eq,Obstruction.polynomial_coeff d _ _ h,abs_one]
  · rcases Nat.eq_zero_or_pos d with rfl|g
    · simp [layer]
    rw [coeff_eq_zero_of_natDegree_lt ((layer_width g).trans_le (le_of_not_gt h))]
    simp

end
end Shortest.Frequency
