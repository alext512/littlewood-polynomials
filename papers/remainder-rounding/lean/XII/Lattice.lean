import XII.Tables

/-! Single bounded remainder search with explicit integer equalities and congruences. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i d j : ℕ} {R : ℤ[X]} {c : ℝ} {r : Bool}

theorem order_sums (hv : R.natDegree < d) (k : ℕ) :
    (X-1)^k ∣ R ↔ ∀ i < k, ∑ j ∈ range d, R.coeff j*(j.choose i:ℤ) = 0 := by
  rw [← C_1,taylor_dvd_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  conv_lhs => lhs; rw [← F167.on_sites hv]
  simp only [wordPoly,_root_.map_sum,C_mul_X_pow_eq_monomial,hasseDeriv_monomial,
    eval_finset_sum,eval_monomial,one_pow,mul_one]
  rw [sum_congr rfl (fun j (_ : j ∈ range d) => mul_comm (j.choose i:ℤ) (R.coeff j))]

def arithmeticTest (n k : ℕ) (r : Bool) (R : ℤ[X]) : Prop :=
  let d := (modulus n k).natDegree
  (∀ i < k, ∑ j ∈ range d, R.coeff j*(j.choose i:ℤ) = 0) ∧
  (r = true → ∀ i < d, ∑ j ∈ range d,
    R.coeff j * ((-1:ℤ)^k * coord (modulus n k) (n-1-j) i) = R.coeff i) ∧
  ∃ u : Fin d → Bool, ∀ i < d, (R.coeff i - ((center n k r %ₘ modulus n k).coeff i +
      2 * ∑ j ∈ range d, (bitPoly u).coeff j * column n k r j i)) % 4 = 0

theorem finite_columns (h : Guards n k) (hv : R.natDegree < (modulus n k).natDegree) :
    arithmeticTest n k r R ↔ (X-1)^k ∣ R ∧ Coset n k r R := by
  have he := (modByMonic_eq_self_iff h.monic).mpr (degree_lt_degree hv)
  have hc : 0 < (modulus n k).natDegree := (Nat.zero_le _).trans_lt hv
  rw [order_sums hv,coset_binary h]
  simp only [arithmeticTest,invariant,residueCheck,he,← mod_eq_iff h.monic,
    shift_columns (bit_degree hc _) h.mod_short.le]
  apply and_congr_right'
  apply and_congr_left'
  apply forall_congr'
  intro _
  constructor
  · intro hm
    ext i
    by_cases hi : i < (modulus n k).natDegree
    · rw [truncated_turn hv h.mod_short.le,hm i hi]
    rw [coeff_eq_zero_of_natDegree_lt ((h.reduced _).trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt (hv.trans_le (le_of_not_gt hi))]
  intro hm i _
  rw [← truncated_turn hv h.mod_short.le,hm]

theorem bounded_test (h : Guards n k) (hc : c ≤ 1) :
    Test n k r c ↔ ∃ R : ℤ[X], R.natDegree < (modulus n k).natDegree ∧
      Size (digitBound n k) R ∧ arithmeticTest n k r R ∧ RealImage n k c R := by
  rw [class_test h]
  constructor
  · rintro ⟨R,hd,hs,ho,hr⟩
    have hh := h.real_bound hc hr
    rw [(modByMonic_eq_self_iff h.monic).mpr (degree_lt_degree hd)] at hh
    exact ⟨R,hd,hh,(finite_columns h hd).mpr ⟨ho,hs⟩,hr⟩
  rintro ⟨R,hd,_,hs,hr⟩
  obtain ⟨ho,he⟩ := (finite_columns h hd).mp hs
  exact ⟨R,hd,he,ho,hr⟩

end
end XII
