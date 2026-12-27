import XII.Convolve

/-! A bounded real correction in the F class, normalized by the kth Taylor coefficient. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ}

def wave (n k : ℕ) :=
  flat (window n) * smoother n k * (X^jump n k-1)^k

theorem wave_box (n k : ℕ) :
    Boxed (2^k * (window n:ℝ)⁻¹) (wave n k) :=
  (smoother_preserves n k _ (by positivity) _ (flat_box _)).diff (by positivity) _ _

theorem Guards.wave_short (h : Guards n k) : (wave n k).natDegree < n := by
  apply lt_of_le_of_lt _ h.short
  refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (flat_degree _) (smoother_degree n k))) ?_)
  rw [natDegree_pow,← C_1,natDegree_X_pow_sub_C]

theorem eval_real (T : ℤ[X]) : eval 1 (T.map toReal) = ((eval 1 T:ℤ):ℝ) := by
  rw [eval_map,← _root_.map_one toReal,eval₂_at_apply]
  rfl

theorem Range.wave_quot (h : Range n k) :
    ∃ U : ℝ[X], wave n k = (modulus n k).map toReal * U ∧
      (gain n k:ℝ) * eval 1 U = (jump n k:ℝ)^k := by
  obtain ⟨A,hA⟩ := smoother_dvd n k
  have he := smoother_eval n k
  rw [hA,eval_mul,eval_real,eval_tail,Int.cast_natCast] at he
  refine ⟨flat (window n) * A * (ones ℝ (jump n k))^k,?_,?_⟩
  · rw [wave,h.form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      map_X,Polynomial.map_one,hA,← mul_geom_sum,← ones,mul_pow]
    ring
  rw [eval_mul,eval_mul,flat_eval (window_pos h.npos),one_mul,← mul_assoc,he,one_mul,eval_pow]
  simp [ones,eval_finset_sum]

/-- Every increment of the quotient by F in [−4,4] is available, at cost Δ. -/
theorem Guards.increment (h : Guards n k) (t : ℝ) (ht : |t| ≤ 4) :
    ∃ U : ℝ[X], eval 1 U = t ∧ ((modulus n k).map toReal * U).natDegree < n ∧
      Boxed (halfSlack n k) ((modulus n k).map toReal * U) := by
  obtain ⟨A,hA,he⟩ := h.toRange.wave_quot
  let c := t * gain n k / (jump n k:ℝ)^k
  have hj : 0 < (jump n k:ℝ) := by exact_mod_cast h.jump_pos
  refine ⟨C c * A,?_,?_⟩
  · rw [eval_mul,eval_C,show c = _ from rfl,div_mul_eq_mul_div,mul_assoc,he,
      mul_div_cancel_right₀ _ (by positivity)]
  rw [mul_left_comm,← hA]
  refine ⟨(natDegree_C_mul_le _ _).trans_lt h.wave_short,?_⟩
  intro i
  rw [coeff_C_mul,abs_mul]
  have hw : 0 < (window n:ℝ) := by exact_mod_cast window_pos h.npos
  calc _
      ≤ |c| * (2^k * (window n:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (wave_box n k i) (abs_nonneg _)
    _ = |t| * (gain n k:ℝ) * 2^k / (window n * (jump n k:ℝ)^k) := by
      rw [show c = t * gain n k / (jump n k:ℝ)^k from rfl,abs_div,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (gain n k)),abs_of_pos (pow_pos hj k)]
      ring
    _ ≤ 4 * (gain n k:ℝ) * 2^k / (window n * (jump n k:ℝ)^k) := by gcongr
    _ ≤ _ := h.step

end
end XII
