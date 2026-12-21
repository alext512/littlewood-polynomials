import Arithmetic.Mixed

/-! After mixed orders vanish, higher neighbors of a prime power all have
the same base. Summing the geometric series removes the logarithmic loss. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

variable {m k d e : ℕ} {a : ℝ} {f : ℕ → ℕ} {s : Finset ℕ}

theorem pp_minFac (hd : IsPrimePow d) (he : IsPrimePow e) (hdiv : d ∣ e) :
    d.minFac = e.minFac := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases he
  rw [minFac_pow_succ hp]
  have hq := Nat.minFac_prime hd.ne_one
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdiv))

theorem log_base_sq (_hp : IsPrimePow d) :
    Real.log d.minFac ^ 2 * (2 / d.minFac) ≤ 8 := by
  have he : (0:ℝ) < d.minFac := by exact_mod_cast Nat.minFac_pos d
  rw [← mul_div_assoc,div_le_iff₀ he]
  linarith [log_sq_le (Nat.minFac_pos d)]

theorem log_totient (hp : IsPrimePow d) :
    Real.log d.minFac * (4+Real.log d) ≤ 16*d.totient := by
  have he : (d:ℝ) ≤ 2*d.totient := by exact_mod_cast twice_totient hp
  have hl := Real.log_natCast_nonneg d
  have ht := mul_le_mul_of_nonneg_right (log_minFac_le hp.pos) (show 0 ≤ 4+Real.log d by positivity)
  linarith [log_sq_le hp.pos,Real.log_le_self (Nat.cast_nonneg (α := ℝ) d)]

namespace Constraints

theorem up_pp (h : Constraints m k a f) (hp : IsPrimePow d) (hs : s ⊆ band m)
    (he : ∀ i ∈ s, IsPrimePow i) :
    width m * (∑ e ∈ s, upCost d e * heft f e) ≤ 192 * k := by
  let t := s.filter (fun i => d ∣ i ∧ IsPrimePow (i/d))
  have ht : ∀ i ∈ t, d ∣ i ∧ IsPrimePow (i/d) := fun i hi => (mem_filter.mp hi).2
  have ht' : t ⊆ s := filter_subset _ _
  have hx (i : ℕ) (hi : i ∈ t) : (i/d).minFac = d.minFac := by
    have hpp := he i (ht' hi)
    exact (pp_minFac (ht i hi).2 hpp (Nat.div_dvd_of_dvd (ht i hi).1)).trans
      (pp_minFac hp hpp (ht i hi).1).symm
  have hQ : ∀ q ∈ t.image (·/d), IsPrimePow q ∧ q.minFac = d.minFac ∧ q ≤ depth m := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact ⟨(ht e he).2,hx e he,(Nat.div_le_self _ _).trans (mem_Icc.mp (hs (ht' he))).2⟩
  have hsum : ∑ i ∈ t, upCost d i * heft f i = ∑ i ∈ s, upCost d i * heft f i := by
    apply sum_filter_of_ne
    intro i _ h0
    exact down_iff.mp (by intro hz; simp [upCost,hz] at h0)
  rw [← hsum]
  calc _
      ≤ (24*k*Real.log d.minFac^2) * ∑ q ∈ t.image (·/d), (q:ℝ)⁻¹ := by
        rw [mul_sum,mul_sum,sum_image]
        · apply sum_le_sum
          intro i hi
          have hpp := he i (ht' hi)
          have hu := up_le hp.pos hpp.pos (ht i hi).1
          rw [ArithmeticFunction.vonMangoldt_apply,if_pos (ht i hi).2,hx i hi] at hu
          have hv := h.pp (hs (ht' hi)) hpp
          rw [← pp_minFac hp hpp (ht i hi).1] at hv
          rw [mul_left_comm]
          refine (mul_le_mul hu hv (mul_nonneg (width_pos h.deep.ge).le (heft_nonneg _ _))
            ((up_nonneg _ _).trans hu)).trans_eq ?_
          ring
        · intro i hi j hj
          exact (Nat.div_left_inj (ht i hi).1 (ht j hj).1).mp
    _ ≤ (24*k*Real.log d.minFac^2) * (2/d.minFac) :=
      mul_le_mul_of_nonneg_left (single_base_inv (Nat.minFac_prime hp.ne_one) hQ) (by positivity)
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (log_base_sq hp) (Nat.cast_nonneg (α := ℝ) k)]

theorem pp_neighbors (h : Constraints m k a f) (hd : d ∈ band m) (hp : IsPrimePow d) :
    width m * row ((band m).erase 1) d f ≤ 384 * k * d.totient := by
  let s := ((band m).erase 1).filter IsPrimePow
  have hs : s ⊆ band m := (filter_subset _ _).trans (erase_subset _ _)
  have he : ∀ i ∈ s, IsPrimePow i := fun i hi => (mem_filter.mp hi).2
  have hr : row s d f = row ((band m).erase 1) d f := by
    apply sum_filter_of_ne
    intro i hi hne
    by_contra hn
    simp [heft,h.no_mixed (mem_of_mem_erase hi) (mem_erase.mp hi).1 hn] at hne
  rw [← hr,row]
  simp only [edge,add_mul,sum_add_distrib,mul_add]
  have hφ : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  nlinarith [h.down_pp hd hs he,h.up_pp hp hs he]

end Constraints

end
end Arithmetic
