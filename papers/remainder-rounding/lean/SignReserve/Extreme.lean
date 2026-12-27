import SignReserve.Lift

namespace SignReserve
open Finset
noncomputable section

/-- The box may have many representatives. Extremality refers only to
the coordinates indexed by the specified sites. -/
def Extreme {r : ℕ} (V : ℕ → ZV r) (S : Finset ℕ) (f : ℕ → ℝ) :=
  ∀ g h : ℕ → ℝ, (∀ i ∈ S, |g i| ≤ 1) → (∀ i ∈ S, |h i| ≤ 1) →
    ∑ i ∈ S, g i • realCol V i = ∑ i ∈ S, f i • realCol V i →
    ∑ i ∈ S, h i • realCol V i = ∑ i ∈ S, f i • realCol V i →
    (∀ i ∈ S, g i + h i = 2*f i) → ∀ i ∈ S, g i = f i

variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {f : ℕ → ℝ}

theorem Extreme.sparse (e : Extreme V S f) (cap : ∀ i ∈ S, |f i| ≤ 1) :
    (interior S f).card ≤ r := by
  by_contra! big
  obtain ⟨c,supp,⟨j,nz⟩,zero⟩ := dependence V (filter_subset _ _) big
  let T := S.filter fun i => c i ≠ 0
  have mem (i) (hi : c i ≠ 0) : i ∈ T :=
    mem_filter.mpr ⟨(mem_filter.mp (supp i hi)).1,hi⟩
  let room i := (1-|f i|)/|c i|
  obtain ⟨a,ma,le⟩ := T.exists_min_image room ⟨j,mem j nz⟩
  have na := (mem_filter.mp ma).2
  have pos : 0 < room a := div_pos (sub_pos.mpr (mem_filter.mp (supp a na)).2) (abs_pos.mpr na)
  have both (i) (hi : i ∈ S) : |f i + room a * c i| ≤ 1 ∧ |f i - room a * c i| ≤ 1 := by
    have bd : |f i| + |room a * c i| ≤ 1 := by
      by_cases eq : c i = 0
      · simpa only [eq,mul_zero,abs_zero,add_zero] using cap i hi
      have u := (le_div_iff₀ (abs_pos.mpr eq)).mp (le i (mem i eq))
      rw [abs_mul,abs_of_pos pos]
      linarith
    exact ⟨(abs_add_le ..).trans bd,(abs_sub ..).trans bd⟩
  have eq := e (fun i => f i + room a * c i) (fun i => f i - room a * c i)
    (fun i h => (both i h).1) (fun i h => (both i h).2)
    (by simp only [add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum,zero,smul_zero,add_zero])
    (by simp only [sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,zero,smul_zero,sub_zero])
    (fun _ _ => by ring) j (mem_filter.mp (supp j nz)).1
  exact mul_ne_zero pos.ne' nz (add_eq_left.mp eq)

end
end SignReserve
