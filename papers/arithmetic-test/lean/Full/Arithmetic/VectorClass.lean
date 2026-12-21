import Arithmetic.VectorIndex

/-! Integral vectors modulo a common constant, with the cyclic action of reversal. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {l J d : ℕ} {u v : ℕ → ℤ} {z : ℂ}

theorem ones_monic (hj : 0 < J) : (ones ℤ J).Monic := by
  rw [← product_ones hj]
  exact list_monic _

theorem divisor_pos (d : ℕ) (hd : d ∈ J.divisors.erase 1) : 0 < d := by
  obtain ⟨he,h⟩ := Nat.mem_divisors.mp (mem_erase.mp hd).2
  exact Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero h)

theorem represents (hj : 0 < J) (G : ℤ[X]) :
    ∃ v, ones ℤ J ∣ G - wordPoly ℤ J v := by
  let R := G %ₘ (ones ℤ J)
  have he : R.natDegree ≤ J-1 :=
    (natDegree_modByMonic_le _ (ones_monic hj)).trans_eq (ones_exact ℤ hj).2
  refine ⟨R.coeff,?_⟩
  rw [word_of_coeff hj he,show R = G %ₘ (ones ℤ J) from rfl,modByMonic_eq_sub_mul_div _ (ones_monic hj),
    sub_sub_cancel]
  exact dvd_mul_right _ _

theorem same_class (hj : 0 < J) :
    ones ℤ J ∣ wordPoly ℤ J u - wordPoly ℤ J v ↔ ∃ c : ℤ, ∀ i < J, u i - v i = c := by
  constructor
  · rintro ⟨A,hA⟩
    have ha : A.natDegree = 0 := by
      by_cases hz : A = 0
      · simp [hz]
      have h := (natDegree_sub_le (wordPoly ℤ J u) (wordPoly ℤ J v)).trans
        (max_le (word_degree _ _) (word_degree _ _))
      rw [hA,natDegree_mul (ones_exact ℤ hj).1 hz,(ones_exact ℤ hj).2] at h
      omega
    refine ⟨A.coeff 0,fun i hi => ?_⟩
    rw [eq_C_of_natDegree_eq_zero ha,mul_comm,← word_const] at hA
    rw [← word_coeff u hi,← word_coeff v hi,← coeff_sub,hA,coeff_C_mul,word_coeff _ hi,mul_one]
  · rintro ⟨c,hc⟩
    refine ⟨C c,?_⟩
    rw [mul_comm,← word_const,wordPoly,wordPoly,wordPoly,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sub_mul,← _root_.map_sub,hc i (mem_range.mp hi),_root_.map_one,one_mul]

theorem pow_mod (hz : z^J = 1) (i : ℕ) : z^(i%J) = z^i := by
  calc
    _ = z^(i%J) * (z^J)^(i/J) := by rw [hz,one_pow,mul_one]
    _ = z^i := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem cyclic (hj : 0 < J) (hl : J-1 ≤ l) (v : ℕ → ℤ) :
    ones ℤ J ∣ reflect l (wordPoly ℤ J v) - wordPoly ℤ J (fun i => v (flip l J i)) := by
  rw [← product_ones hj,list_dvd_iff divisor_pos]
  intro d hd z hz
  have hn := hz.ne_zero (divisor_pos d hd).ne'
  have he : z ^ J = 1 := by
    obtain ⟨_,h⟩ := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    rw [h,pow_mul,hz.pow_eq_one,one_pow]
  rw [_root_.map_sub,sub_eq_zero,eval_reflect hn ((word_degree _ _).trans hl)]
  simp only [wordPoly,map_sum,map_mul,aeval_C,map_pow,aeval_X,mul_sum]
  have hi (i) (_ : i ∈ range J) := mem_range.mpr (flip_lt hj l i)
  have hi' (i) (ha : i ∈ range J) := flip_flip hl (mem_range.mp ha)
  apply sum_nbij' (flip l J) (flip l J) hi hi hi' hi'
  intro i h
  have h' := mem_range.mp h
  rw [flip_flip hl h',flip,pow_mod he,mul_left_comm,inv_pow,
    ← pow_sub₀ _ hn (show i ≤ l by omega)]

theorem invariant (hj : 0 < J) (hl : J-1 ≤ l)
    (hv : ones ℤ J ∣ wordPoly ℤ J v - reflect l (wordPoly ℤ J v)) :
    ∀ i < J, v (flip l J i) = v i := by
  have he : ones ℤ J ∣ wordPoly ℤ J v - wordPoly ℤ J (fun i => v (flip l J i)) := by
    simpa only [sub_add_sub_cancel] using dvd_add hv (cyclic hj hl v)
  obtain ⟨c,hc⟩ := (same_class hj).mp he
  have h : (J:ℤ)*c = 0 := by
    calc
      _ = ∑ _ ∈ range J, c := by simp
      _ = ∑ i ∈ range J, (v i-v (flip l J i)) :=
        sum_congr rfl fun i hi => (hc i (mem_range.mp hi)).symm
      _ = 0 := by rw [sum_sub_distrib,flip_sum hj hl,sub_self]
  have hz := (mul_eq_zero.mp h).resolve_left (by positivity)
  exact fun i hi => (sub_eq_zero.mp ((hc i hi).trans hz)).symm

theorem vector (hj : 0 < J) (hl : J-1 ≤ l) (G : ℤ[X]) (hg : ClassMirror (ones ℤ J) G l) :
    ∃ v, ones ℤ J ∣ G - wordPoly ℤ J v ∧ ∀ i < J, v (flip l J i) = v i := by
  obtain ⟨v,hv⟩ := represents hj G
  refine ⟨v,hv,invariant hj hl ?_⟩
  rw [← product_ones hj] at hv hg ⊢
  exact ((classMirror_congr divisor_pos hv).mp hg).dvd_diff divisor_pos
    ((word_degree _ _).trans hl)

end
end Arithmetic.Component
