import LocalXII.SelectionE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {k n s j t : ℕ}

theorem floor_decided (k t : ℕ) : rootCost k ≤ t ↔ 4*k ≤ t^2 := by
  rw [rootCost,Nat.ceil_le]
  have eq : (2 * Real.sqrt k)^2 = (4:ℝ)*k := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
  rw [← sq_le_sq₀ (by positivity) (by positivity),eq]
  exact_mod_cast Iff.rfl

theorem cut_decided (n k j : ℕ) :
    j ≤ min (r n k) k ↔ j ≤ k ∧ ∀ t ∈ Ico 1 j, spend t ≤ T n-1-k := by
  rw [le_min_iff]
  constructor
  · exact fun h => ⟨h.2,fun _ ht => cut_first ((mem_Ico.mp ht).2.trans_le h.1)⟩
  rintro ⟨hj,h⟩
  refine And.intro ?_ hj
  by_contra! p
  exact (not_le_of_gt (cut_break (T n-1-k))) (h _ (mem_Ico.mpr ⟨r_pos _ _,p⟩))

def remaining (n k : ℕ) := (Icc 1 (radius k)).filter fun s => IsPrimePow s ∧ ¬2 ∣ s ∧ ¬s ∣ n

def rates (n k : ℕ) : Finset ℝ := by
  classical
  exact insert (floorLog k) (insert (logTwoRate k (min (r n k) k))
    ((remaining n k).image (score k)))

theorem mem_rates : ∀ a : ℝ, a ∈ rates n k ↔ a = floorLog k ∨
    a = logTwoRate k (min (r n k) k) ∨ ∃ s ∈ remaining n k, score k s = a := by
  classical
  intro a
  simp [rates]

theorem truncated (n : ℕ) (hk : 0 < k) : IsGreatest (↑(rates n k) : Set ℝ) (rate n k) := by
  have two : Real.log 2 ≤ floorLog k := le_trans
    (by linarith [Real.log_two_lt_d9]) (floor_one hk)
  have short : logTwoRate k k = Real.log 2 := by
    rw [logTwoRate,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  have less : k ≤ r n k → logTwoRate k (r n k) ≤ floorLog k := by
    intro h
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (k:ℝ))
      (show (k:ℝ) ≤ r n k by exact_mod_cast h)).trans (short.le.trans two)
  constructor
  · rw [Finset.mem_coe,mem_rates]
    rcases le_or_gt (logB n k) (floorLog k) with below|above
    · exact Or.inl (max_eq_right below)
    rw [rate,max_eq_left above.le]
    have mem := (maxB n hk).1
    rcases mem with e|⟨d,hd,od,ne,e⟩
    · have lt : r n k < k := lt_of_not_ge <| fun h =>
        (not_le_of_gt above) (e.le.trans (less h))
      exact Or.inr (Or.inl (by rw [min_eq_left lt.le]; exact e))
    · have fit := local_power hk hd (above.le.trans e.le)
      exact Or.inr (Or.inr ⟨d,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hd.pos,fit⟩,hd,od,ne⟩,e.symm⟩)
  · intro a ha
    rw [Finset.mem_coe,mem_rates] at ha
    rcases ha with rfl|e|⟨s,hs,rfl⟩
    · exact le_max_right _ _
    · rw [e]
      rcases min_choice (r n k) k with h|h
      · rw [h]; exact (lowB n hk).trans (le_max_left _ _)
      · rw [h,short]; exact two.trans (le_max_right _ _)
    · obtain ⟨_,hs,ho,miss⟩ := mem_filter.mp hs
      exact (missB hk hs ho miss).trans (le_max_left _ _)

end Spec

end
end LocalXII
