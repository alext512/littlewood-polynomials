import LocalXII.CircleQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

def mapBits (D n : ℕ) := (D+1)*Spec.digits n

theorem digits_full (n : ℕ) : (1:ℝ)+2*n ≤ 2^Spec.digits n := by
  have b : 2*n < 2^Spec.digits n := Nat.lt_pow_succ_log_self (by decide) _
  exact_mod_cast (show 1+2*n ≤ 2^Spec.digits n by omega)

theorem Circle.column (c : Circle D P) (h : j ≤ n) (i : ℕ) :
    |((X^j%ₘ P).map toReal).coeff i| ≤ 2^(D*Spec.digits n) := by
  have x := coord_norm (c.monic.map toC) c.unit n j h i
  rw [coord_map c.monic,c.monic.natDegree_map] at x
  change ‖((coord P j i:ℤ):ℂ)‖ ≤ _ at x
  rw [Complex.norm_intCast] at x
  rw [coeff_map,Nat.mul_comm D,pow_mul]
  change |((coord P j i:ℤ):ℝ)| ≤ _
  exact x.trans ((pow_le_pow_left₀ (by positivity) (digits_full n) _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) c.size))

theorem sum_cost (f : ℕ → ℝ) (h : ∀ i ≤ n, |f i| ≤ 2^b) :
    |∑ i ∈ range (n+1), f i| ≤ 2^(b+Spec.digits n) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => (2:ℝ)^b) (fun i hi =>
    h i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left ((show (n:ℝ)+1 ≤ 1+2*n by linarith).trans
    (digits_full n)) (by positivity)

theorem Height.rem (a : Height b A) (c : Circle D P) (low : A.natDegree ≤ n) :
    Height (b+mapBits D n) (A %ₘ P.map toReal) := by
  intro i
  rw [← pack_back (P:=A) (Nat.lt_succ_of_le low),pack,in_sum _ (c.monic.map _),finset_sum_coeff]
  rw [mapBits,Nat.succ_mul,← add_assoc]
  refine sum_cost _ (fun j hj => ?_)
  rw [term_mod P c.monic,coeff_C_mul,abs_mul,pow_add]
  exact mul_le_mul (a j) (c.column hj i) (abs_nonneg _) (by positivity)

end Cost

end
end LocalXII
