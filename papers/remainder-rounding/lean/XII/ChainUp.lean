import XII.MixedUp

/-! The full return cost from distinct-base mixed neighbors is at most 8A c_s/h. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {n k s t D P Q x : ℕ} {S : Finset ℕ} {A : ℝ}

theorem Range.chain_decay (h : Range n k) (hs : IsPrimePow s) (hx : IsPrimePow x)
    (he : x.minFac = s.minFac) :
    (raised n k (s*x):ℝ) ≤ 2 + 4*depth n k s * (x:ℝ)⁻¹ := by
  have ht := pp_mul_same hs hx he.symm
  have hb := h.b_phi ht
  rw [← pp_base hs ht (dvd_mul_right _ _),mul_assoc,← depth_phi n k hs] at hb
  have hφ : (s.totient:ℝ)*x ≤ 2*(s*x).totient := by
    exact_mod_cast (Nat.mul_le_mul_left s.totient (twice_totient hx)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 (Nat.totient_super_multiplicative s x))
  have hs' : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs.pos
  have hx' : (0:ℝ) < x := by exact_mod_cast hx.pos
  have hh : (b n k (s*x):ℝ) ≤ 4*depth n k s * (x:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hx']
    apply le_of_mul_le_mul_right _ hs'
    linarith [mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg (α:=ℝ) (b n k (s*x)))]
  have hu : (raised n k (s*x):ℝ) ≤ b n k (s*x) + (2:ℝ) := by
    rw [raised_of_ne ht.ne_one]
    exact_mod_cast (h.free ht).2
  linarith

theorem Range.upper_chain (h : Range n k) (hs : IsPrimePow s) (hd : 0 < D)
    (hu : ∀ x ∈ S, IsPrimePow x ∧ x.minFac = s.minFac ∧ x ≤ D) :
    (∑ x ∈ S, Λ x * (raised n k (s*x):ℝ)) ≤ 2*Real.log D + 8*depth n k s := by
  have hp := Nat.minFac_prime hs.ne_one
  have hc := single_base_log hp hd hu
  have hi := single_base_inv hp hu
  have hq : (0:ℝ) < s.minFac := by exact_mod_cast hp.pos
  have hdp := h.depth_pos hs
  have hl := Real.log_natCast_nonneg s.minFac
  have he (x : ℕ) (hS : x ∈ S) :
      Λ x * (raised n k (s*x):ℝ) ≤
      Real.log s.minFac * 2 + (4*depth n k s*Real.log s.minFac) * (x:ℝ)⁻¹ := by
    obtain ⟨hx,hx',_⟩ := hu x hS
    rw [lambda_pp hx,hx']
    linarith [mul_le_mul_of_nonneg_left (h.chain_decay hs hx hx') hl]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hb : (4*depth n k s*Real.log s.minFac) * (2/(s.minFac:ℝ)) ≤ 8*depth n k s := by
    rw [← mul_div_assoc,div_le_iff₀ hq]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_self hq.le) hdp.le]
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*depth n k s*Real.log s.minFac by positivity)]

theorem Range.return_cost (h : Range n k) (ha : Cheb A) (hs : IsPrimePow s)
    (hu : ∀ x ∈ S, Pair s x) :
    (∑ x ∈ S, Λ x * (raised n k (s*x):ℝ)) ≤ 8*A*depth n k s := by
  let T := S.filter (fun x => level k ≤ mix n k s x)
  have he : (∑ x ∈ S, Λ x * (raised n k (s*x):ℝ)) = mass T := by
    rw [mass,sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have hp := hu x hx
    rw [raised_of_ne hp.ne,hp.copies_eq]
    split <;> simp
  rw [he]
  have ht : ∀ x ∈ T, 0 < x ∧ (x:ℝ) ≤ 8*depth n k s := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    exact ⟨(hu x hx).right.pos,h.mixed_extent (hu x hx) hc⟩
  have := h.depth_pos hs
  exact (ha.interval (by positivity) ht).trans (le_of_eq (by ring))

theorem Range.up_pp (h : Range n k) (ha : Cheb A) (hs : IsPrimePow s) (hd : 0 < D) :
    upSum (raised n k) D s ≤ 2*Real.log D + (8+8*A)*depth n k s := by
  let S := (Icc 1 D).filter IsPrimePow
  have he : upSum (raised n k) D s = ∑ x ∈ S, Λ x * (raised n k (s*x):ℝ) := by
    symm
    apply sum_filter_of_ne
    intro x _ hu
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hu)
  rw [he,← sum_filter_add_sum_filter_not S (fun x => x.minFac = s.minFac)]
  have hh := h.upper_chain hs hd (S:=S.filter (fun x => x.minFac = s.minFac)) (by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact ⟨hp,he,(mem_Icc.mp hx).2⟩)
  have ht := h.return_cost ha hs (S:=S.filter (fun x => ¬x.minFac = s.minFac)) (by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨hs,(mem_filter.mp hx).2,Ne.symm he⟩)
  exact (add_le_add hh ht).trans (le_of_eq (by ring))

end
end XII
