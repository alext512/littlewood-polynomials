import Arithmetic.Counting
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A bound for the remainder basis. Stripping one linear factor at a
time avoids exponential growth in the length. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {P Q : ℂ[X]} {z : ℂ} {n i j : ℕ}

def UnitRoots (P : ℂ[X]) : Prop := ∀ z, P.IsRoot z → ‖z‖ = 1

theorem UnitRoots.of_dvd (h : UnitRoots P) (hd : Q ∣ P) : UnitRoots Q :=
  fun z hz => h z (eval_eq_zero_of_dvd_of_eval_eq_zero hd hz)

theorem UnitRoots.mul (h : UnitRoots P) (g : UnitRoots Q) : UnitRoots (P*Q) := by
  intro z hz
  rw [IsRoot,eval_mul,mul_eq_zero] at hz
  exact hz.elim (h z) (g z)

theorem UnitRoots.pow (h : UnitRoots P) (k : ℕ) : UnitRoots (P^k) := by
  intro z hz
  rw [IsRoot,eval_pow] at hz
  exact h z (by by_contra he; exact pow_ne_zero k he hz)

theorem UnitRoots.prod {ι : Type} (s : Finset ι) (f : ι → ℂ[X])
    (h : ∀ i ∈ s, UnitRoots (f i)) : UnitRoots (∏ i ∈ s, f i) := by
  intro z hz
  obtain ⟨i,hi,he⟩ := (isRoot_prod _ _ _).mp hz
  exact h i hi z he

theorem unit_difference (hn : 0 < n) : UnitRoots (X^n - 1) := by
  intro z hz
  rw [IsRoot,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] at hz
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne',← norm_pow,hz,norm_one]

theorem unit_linear : UnitRoots (X-1) := by simpa using unit_difference (n := 1) (by decide)

theorem unit_cyclo (hn : 0 < n) : UnitRoots (cyclotomic n ℂ) :=
  (unit_difference hn).of_dvd (cyclotomic.dvd_X_pow_sub_one n ℂ)

theorem mul_mod_mul (hp : P.Monic) (hq : Q.Monic) (A : ℂ[X]) :
    P*A %ₘ (P*Q) = P*(A %ₘ Q) := by
  have hd : P*Q ∣ P*A - P*(A %ₘ Q) := by
    rw [← mul_sub]
    apply mul_dvd_mul_left
    rw [modByMonic_eq_sub_mul_div _ hq,sub_sub_cancel]
    exact dvd_mul_right _ _
  rw [coeff_mod_congr (hp.mul hq) hd]
  by_cases h : Q = 1
  · simp [h]
  apply (modByMonic_eq_self_iff (hp.mul hq)).mpr
  apply degree_lt_degree
  rw [natDegree_mul hp.ne_zero hq.ne_zero]
  exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left (natDegree_modByMonic_lt _ hq h) _)

theorem mod_linear_step (z : ℂ) (hq : Q.Monic) (j : ℕ) :
    X^(j+1) %ₘ ((X-C z)*Q) =
      C z * (X^j %ₘ ((X-C z)*Q)) + (X-C z)*(X^j %ₘ Q) := by
  have he : (X:ℂ[X])^(j+1) = C z * X^j + (X-C z)*X^j := by ring
  rw [he,add_modByMonic,mul_mod_mul (monic_X_sub_C z) hq,C_mul' z (X^j),smul_modByMonic,
    smul_eq_C_mul]

theorem coeff_linear (hz : ‖z‖ = 1) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i, ‖Q.coeff i‖ ≤ A) (i : ℕ) : ‖((X-C z)*Q).coeff i‖ ≤ 2*A := by
  rw [sub_mul,coeff_sub,coeff_C_mul,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · cases i with
    | zero => simpa using ha
    | succ i => rw [coeff_X_mul]; exact h i
  · rw [norm_mul,hz,one_mul]
    exact h i

theorem linear_growth (hz : ‖z‖ = 1) (hq : Q.Monic) {A : ℝ} (ha : 1 ≤ A)
    (ih : ∀ j ≤ n, ∀ i, ‖coord Q j i‖ ≤ A) (hj : j ≤ n) (i : ℕ) :
    ‖coord ((X-C z)*Q) j i‖ ≤ (1+2*(j:ℝ))*A := by
  induction j with
  | zero =>
    have hp := (monic_X_sub_C z).mul hq
    have hg : (1:ℂ[X]).degree < ((X-C z)*Q).degree := by
      apply degree_lt_degree
      rw [natDegree_one,natDegree_mul (monic_X_sub_C z).ne_zero hq.ne_zero,natDegree_X_sub_C]
      omega
    rw [coord,pow_zero,(modByMonic_eq_self_iff hp).mpr hg,coeff_one]
    split <;> simp <;> linarith
  | succ j hs =>
    have hj' : j ≤ n := by omega
    rw [coord,mod_linear_step z hq,coeff_add,coeff_C_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,one_mul]
    refine (add_le_add (hs hj') (coeff_linear hz (by linarith) (Q := X^j %ₘ Q)
      (ih j hj') i)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem coord_norm (hp : P.Monic) (hu : UnitRoots P) (n : ℕ) :
    ∀ j ≤ n, ∀ i, ‖coord P j i‖ ≤ (1+2*(n:ℝ))^P.natDegree := by
  induction P using WellFounded.induction (measure (fun Q : ℂ[X] => Q.natDegree)).wf with
  | h P ih =>
    by_cases h1 : P = 1
    · simp [h1,coord]
    have hp' := hp.natDegree_pos.mpr h1
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (ne_of_gt (by
      rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hp'))
    have hz' := hu z hz
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr hz
    have hq := (monic_X_sub_C z).of_mul_monic_left hp
    have hd : ((X-C z)*Q).natDegree = Q.natDegree+1 := by
      rw [natDegree_mul (monic_X_sub_C z).ne_zero hq.ne_zero,natDegree_X_sub_C,add_comm]
    have ih' := ih Q (show Q.natDegree < ((X-C z)*Q).natDegree by omega) hq
      (hu.of_dvd (dvd_mul_left _ _))
    intro j hj i
    refine (linear_growth hz' hq (one_le_pow₀ (by simp)) ih' hj i).trans ?_
    rw [hd,pow_succ']
    gcongr

end
end Arithmetic
