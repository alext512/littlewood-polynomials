import Arithmetic.Motion

/-! A compulsory, nonzero primitive evaluation forces variation of the
residue means along a shift by a multiple of the coarser period. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def harmonic (J : ℕ) (u : ℕ → ℝ) (z : ℂ) := ∑ j ∈ range J, (u j:ℂ)*z^j

variable {m k n T p J L : ℕ} {u : ℕ → ℝ} {z : ℂ} {s : Finset ℕ} {G : ℤ[X]}

theorem moving_phase (hp : 0 < p) (hz : z^p = 1) (hl : z^L ≠ 1) :
    ∃ d : ℕ, L ∣ d ∧ 1 ≤ ‖z^d-1‖ := by
  have he : ∑ i ∈ range p, z^(L*i) = 0 := by
    simp only [pow_mul]
    rw [geom_sum_eq hl,pow_right_comm,hz,one_pow,sub_self,zero_div]
  have hh : ∑ i ∈ range p, (z^(L*i)-1) = -(p:ℂ) := by
    rw [sum_sub_distrib,he,sum_const,card_range,nsmul_one,zero_sub]
  by_contra! h
  have hu := norm_sum_le (range p) (fun i => z^(L*i)-1)
  rw [hh,norm_neg,Complex.norm_natCast] at hu
  have hv : ∑ i ∈ range p, ‖z^(L*i)-1‖ < ∑ _ ∈ range p, (1:ℝ) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne') fun _ _ => h _ (dvd_mul_right _ _)
  rw [sum_const,card_range,nsmul_one] at hv
  exact (not_lt_of_ge hu) hv

theorem harmonic_motion (h : Function.Periodic u J) (hz : z^J = 1) (hu : ‖z‖ = 1)
    {d : ℕ} (hd : 1 ≤ ‖z^d-1‖) : ‖harmonic J u z‖ ≤ motion J d u := by
  have hh : Function.Periodic (fun j => (u j:ℂ)*z^j) J :=
    fun j => by dsimp only; rw [h _,pow_add,hz,mul_one]
  have he : harmonic J u z * (z^d-1) =
      ∑ j ∈ range J, ((u j:ℂ)-u (j+d))*z^(j+d) := by
    simp only [harmonic,mul_sub,mul_one,sum_mul,sub_mul,sum_sub_distrib,← mul_assoc]
    rw [period_sum hh d]
    exact congrArg (· - harmonic J u z) (sum_congr rfl fun j _ => by rw [mul_assoc,pow_add])
  refine (le_mul_of_one_le_right (norm_nonneg _) hd).trans ?_
  rw [← norm_mul,he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => by
    rw [norm_mul,norm_pow,hu,one_pow,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    rfl

theorem harmonic_column (u : ℕ → ℝ) (T : ℕ) (hz : z^J = 1) :
    harmonic J (column T (table J u)) z = ∑ j ∈ range (T*J), (u j:ℂ)*z^j := by
  unfold harmonic column
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm,← grid_flat]
  apply grid_congr
  intro i _ j hj
  rw [table_at _ _ hj,pow_add,mul_comm i J,pow_mul,hz,one_pow,one_mul]

theorem harmonic_trunc (hu : ∀ j < n, |u j| ≤ 1) (h : Grid n T J)
    (hz : z^J = 1) (hu' : ‖z‖ = 1) :
    ‖moment n u z 0‖ ≤ ‖harmonic J (column T (table J u)) z‖ + J := by
  simp only [moment,pow_zero,mul_one,harmonic_column _ _ hz]
  rw [← sum_range_add_sum_Ico (fun j => (u j:ℂ)*z^j) h.le]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro j hj
    rw [norm_mul,norm_pow,hu',one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hu _ (mem_Ico.mp hj).2
  · rw [nsmul_one,Nat.card_Ico]
    have := h.lt
    exact_mod_cast (show n-T*J ≤ J by omega)

theorem Lone.motion (hp : Lone p s) (hs : Roster m k s) (hn : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G)
    (hw : Realizes n (orderPoly m k) (listPoly s) G u) (hu : ∀ j < n, |u j| ≤ 1)
    (h : Grid n T J) (hj : p ∣ J) (hl : ¬p ∣ L) :
    ∃ d : ℕ, L ∣ d ∧ Real.exp (score k p) ≤ Arithmetic.motion J d (column T (table J u)) + J := by
  obtain ⟨z,hz,he⟩ := hp.lower hs hn ha
  have hm : z ∈ nodes s := mem_nodes.mpr ⟨p,mem_insert_of_mem hp.mem,hp.prime.pos,hz⟩
  have hv := hs.moment (Subset.refl _) hw hm 0 (Nat.zero_le _)
  rw [pair_zero,eval_toC] at hv
  have hz' := (hz.pow_eq_one_iff_dvd J).mpr hj
  have hu' := node_unit hm
  obtain ⟨d,hd,hz0⟩ := moving_phase hp.prime.pos hz.pow_eq_one
    (mt (hz.pow_eq_one_iff_dvd L).mp hl)
  refine ⟨d,hd,he.trans ?_⟩
  rw [← hv]
  exact (harmonic_trunc hu h hz' hu').trans
    (add_le_add (harmonic_motion (column_periodic (table_periodic J u) T) hz' hu' hz0) le_rfl)

end
end Arithmetic
