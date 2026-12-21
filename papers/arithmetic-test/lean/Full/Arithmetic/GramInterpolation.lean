import Arithmetic.ColumnDiscrepancy

/-! The inverse produces a real correction polynomial preserving the
full congruence, including the extra ordinary moment. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m n k : ℕ} {a E : ℝ} {w : ℕ → ℝ} {D G : ℤ[X]} {P : ℝ[X]} {r : Bool}

theorem word_sub (n : ℕ) (u v : ℕ → ℂ) :
    wordPoly ℂ n (u-v) = wordPoly ℂ n u - wordPoly ℂ n v := by
  simp only [wordPoly,Pi.sub_apply,_root_.map_sub,sub_mul,sum_sub_distrib]

theorem real_interpolate (hm : Regular m) (hm' : 32768 ≤ m)
    (hs : Roster m k (retained m k a)) (hn : m^36 ≤ n) (hP : P.natDegree < n)
    (hp : (pad m k (retained m k a)).map toReal ∣ P)
    (he : ∀ d ∈ extra m k \ retained m k a, ∀ z, IsPrimitiveRoot z d →
      ‖eval z (P.map rC)‖ ≤ E)
    (h1 : |moment n k P| ≤ E/n) :
    ∃ B : ℝ[X], B.natDegree < n ∧ (strongPoly m k).map toReal ∣ B-P ∧
      ∀ j, |B.coeff j| ≤ 336 * (m:ℝ)^10 * (E/n) := by
  have hn' := (pow_pos (by omega : 0 < m) 36).trans_le hn
  have hh := discrepancy_bound hs hn' hP hp he h1
  have h0 := (abs_nonneg _).trans h1
  obtain ⟨u,hu,hb⟩ := solve hm hm' hs.pos hs.bound hn (by decide : 0 ≤ 1) h0 _ hh
  have ha := (measure_iff (u := u - (P.map rC).coeff)
    (hs.move hs.sub (Subset.refl _)) hn').mp (by rw [measure_sub,hu,sub_self])
  rw [word_sub,word_of_coeff hn' (natDegree_map_le.trans (by omega)),← rC_toReal] at ha
  have hc : CoeffBound (wordPoly ℂ n u) (336 * (m:ℝ)^10 * (E/n)) := by
    intro j
    by_cases hj : j < n
    · rw [word_coeff _ hj]; exact hb j hj
    · rw [coeff_eq_zero_of_natDegree_lt ((word_degree _ _).trans_lt (by omega)),norm_zero]
      positivity
  exact ⟨_,(project_degree _).trans_lt ((word_degree _ _).trans_lt (by omega)),
    project_congr ha,hc.project⟩

end
end Arithmetic.Legendre
