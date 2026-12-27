import XII.Guards
import Arithmetic.Ideal

/-! The real normalized geometric factors contract the coefficient sup norm. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {d n k Z : ℕ} {W : ℝ[X]} {c : ℝ}

def flat (d : ℕ) : ℝ[X] := C (d:ℝ)⁻¹ * ones ℝ d

def Boxed (c : ℝ) (W : ℝ[X]) : Prop := ∀ i, |W.coeff i| ≤ c

def Preserves (U : ℝ[X]) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ W : ℝ[X], Boxed c W → Boxed c (W*U)

theorem Boxed.shift (h : Boxed c W) (hc : 0 ≤ c) (Z : ℕ) :
    Boxed c (W * X^Z) := by
  intro i
  rw [coeff_mul_X_pow']
  split
  · exact h _
  rwa [abs_zero]

theorem Boxed.diff (h : Boxed c W) (hc : 0 ≤ c) (Z k : ℕ) :
    Boxed (2^k*c) (W * (X^Z-1)^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    intro i
    rw [pow_succ,pow_succ,← mul_assoc,mul_sub,mul_one,coeff_sub]
    refine (abs_sub _ _).trans ?_
    have ht := ih.shift (by positivity) Z i
    linarith [ih i]

theorem flat_box (d : ℕ) : Boxed (d:ℝ)⁻¹ (flat d) := by
  intro i
  rw [flat,coeff_C_mul,← word_const]
  by_cases hi : i < d
  · rw [word_coeff _ hi,mul_one,abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  rw [coeff_eq_zero_of_natDegree_lt ((word_degree d _).trans_lt (by omega)),mul_zero,abs_zero]
  positivity

theorem flat_eval (hd : 0 < d) : eval 1 (flat d) = 1 := by
  simp [flat,ones,eval_finset_sum,hd.ne']

theorem flat_degree (d : ℕ) : (flat d).natDegree ≤ d-1 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [← word_const]
  exact word_degree _ _

theorem flat_dvd (hd : 1 < d) :
    cyclotomic d ℝ ∣ flat d := by
  apply dvd_mul_of_dvd_right
  have he := cyclo_dvd_geom (by omega : 0 < d) (one_dvd d)
    (fun h => hd.ne' (Nat.eq_one_of_dvd_one h))
  simpa only [Nat.div_one,geom,pow_one,map_cyclotomic,Polynomial.map_sum,Polynomial.map_pow,
    map_X,ones] using Polynomial.map_dvd toReal he

theorem flat_preserves (hd : 0 < d) : Preserves (flat d) := by
  intro c hc W hw i
  rw [flat,mul_left_comm,ones,mul_sum,coeff_C_mul,finset_sum_coeff,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _
      ≤ ∑ _j ∈ range d, c := sum_le_sum fun j _ => hw.shift hc j i
    _ = _ := by simp

theorem preserves_one : Preserves 1 :=
  fun _ _ _ h => by rwa [mul_one]

theorem Preserves.mul {U V : ℝ[X]} (a : Preserves U) (b : Preserves V) : Preserves (U*V) := by
  intro c hc W hw
  rw [← mul_assoc]
  exact b c hc _ (a c hc W hw)

theorem Preserves.pow {U : ℝ[X]} (a : Preserves U) (k : ℕ) : Preserves (U^k) := by
  induction k with
  | zero => rw [pow_zero]; exact preserves_one
  | succ k ih => rw [pow_succ]; exact ih.mul a

def smoother (n k : ℕ) : ℝ[X] := ∏ d ∈ others k, flat d ^ copies n k d

theorem smoother_preserves (n k : ℕ) : Preserves (smoother n k) :=
  Finset.prod_induction _ Preserves (fun _ _ => Preserves.mul) preserves_one fun _ hd =>
    (flat_preserves (lt_trans Nat.one_pos (mem_others.mp hd).1)).pow _

theorem smoother_eval (n k : ℕ) : eval 1 (smoother n k) = 1 := by
  rw [smoother,eval_prod]
  apply prod_eq_one
  intro d hd
  rw [eval_pow,flat_eval (lt_trans Nat.one_pos (mem_others.mp hd).1),one_pow]

theorem smoother_dvd (n k : ℕ) : (tailPoly n k).map toReal ∣ smoother n k := by
  rw [tailPoly,Polynomial.map_prod]
  apply prod_dvd_prod_of_dvd
  intro d hd
  rw [Polynomial.map_pow,map_cyclotomic]
  exact pow_dvd_pow_of_dvd (flat_dvd (mem_others.mp hd).1) _

theorem smoother_degree (n k : ℕ) : (smoother n k).natDegree ≤ spanCost n k := by
  refine (natDegree_prod_le _ _).trans (sum_le_sum ?_)
  intro d _
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ (flat_degree d)

end
end XII
