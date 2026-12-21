import Arithmetic.ManuscriptTwo

/-! A most frequent request and flag in every block, and the precise
necessary limiting parameters even for the union of all requests. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

theorem largest_request {m : ℕ} (hm : 2 ≤ m) :
    ∃ k, 0 < k ∧ k ≤ cap m ∧ ∃ r : Bool,
      ((exceptions m).card:ℝ) ≤ 2*(cap m:ℝ)*(gaps m k r).card ∧
      ∀ j, 0 < j → j ≤ cap m → ∀ r', (gaps m j r').card ≤ (gaps m k r).card := by
  let S := (Icc 1 (cap m)) ×ˢ (univ : Finset Bool)
  have hc : 0 < cap m := by
    by_contra! h
    have hh := cap_lower hm
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hh
    exact (not_le_of_gt (by positivity)) hh
  have hn : S.Nonempty := ⟨(1,false),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,hc⟩,mem_univ _⟩⟩
  obtain ⟨⟨k,r⟩,hk,hu⟩ := exists_max_image S (fun w => (gaps m w.1 w.2).card) hn
  obtain ⟨hk0,hk'⟩ := mem_Icc.mp (mem_product.mp hk).1
  have hh (j : ℕ) (hj : 0 < j) (hj' : j ≤ cap m) (r' : Bool) :
      (gaps m j r').card ≤ (gaps m k r).card :=
    hu (j,r') (mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,mem_univ _⟩)
  exact ⟨k,hk0,hk',r,simultaneous_le (fun j hj hj' r' => by exact_mod_cast hh j hj hj' r'),hh⟩

theorem extract_all {M : ℕ → ℕ} {c : ℝ} (hm : Tendsto M atTop atTop)
    (hc : Above M (fun i => ((exceptions (M i)).card:ℝ)) c) :
    ∃ x : ℝ, ∃ (σ K : ℕ → ℕ) (R : ℕ → Bool), Tendsto σ atTop atTop ∧
      Regime (M ∘ σ) K x ∧ ManyGaps (M ∘ σ) K R c := by
  have hh : ∀ᶠ i in atTop, ∃ k r, (0 < k ∧ k ≤ cap (M i)) ∧
      ((exceptions (M i)).card:ℝ) ≤ (M i:ℝ)^3*(gaps (M i) k r).card := by
    filter_upwards [hm.eventually_ge_atTop 4] with i hi
    have hmi : 2 ≤ M i := by omega
    obtain ⟨k,hk,hk',r,he,_⟩ := largest_request hmi
    have hu : 2 * cap (M i) ≤ (M i)^3 := calc
      _ ≤ 4 * (M i)^2 := by have := cap_upper hmi; omega
      _ ≤ (M i) * (M i)^2 := Nat.mul_le_mul_right _ hi
      _ = _ := by ring
    exact ⟨k,r,⟨hk,hk'⟩,he.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity))⟩
  obtain ⟨τ,hτ,hh'⟩ := frequently_iff_seq_forall.mp hh.frequently
  choose K R hK hR using hh'
  have hg : ManyGaps (M ∘ τ) K R c :=
    (hc.subseq hτ).of_poly (hm.comp hτ) 3 (Eventually.of_forall hR)
  obtain ⟨x,σ,hσ,hr⟩ := extract_regime (hm.comp hτ) (Eventually.of_forall hK)
  exact ⟨x,τ ∘ σ,K ∘ σ,R ∘ σ,hτ.comp hσ,hr,hg.subseq hσ⟩

theorem joint_critical {M : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    (hc : Above M (fun i => ((exceptions (M i)).card:ℝ)) (1/8)) :
    ∃ (σ K : ℕ → ℕ) (R : ℕ → Bool), Tendsto σ atTop atTop ∧
      Regime (M ∘ σ) K (3/8) ∧ ManyGaps (M ∘ σ) K R (1/8) ∧
      ∃ b, LimitComparison (3/8) (1/8) b ∧ b = 1 := by
  obtain ⟨x,σ,K,R,hσ,h,hg⟩ := extract_all hm hc
  obtain ⟨hx,hb⟩ := (ContinuousTime.seventy h hg (by norm_num)).2 rfl
  subst x
  exact ⟨σ,K,R,hσ,h,hg,hb⟩

end
end Arithmetic
