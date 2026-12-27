import Arithmetic.Aggregate

namespace Arithmetic
open Finset Filter
open scoped Classical
noncomputable section

variable {m n N : ℕ} {a b : ℝ}

def slice (D : ℕ → Prop) (m : ℕ) :=
  (Ico (block m) (2 * block m)).filter D

def sumThrough (D : ℕ → Prop) (N : ℕ) :=
  (range (N+1)).filter D

def UpTo (A : ℕ → Finset ℕ) (a : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ Y : ℝ in atTop, ((A ⌊Y⌋₊).card : ℝ) ≤ Y ^ (a+η)

theorem mem_slice {D : ℕ → Prop} : n ∈ slice D m ↔ InBlock m n ∧ D n := by
  simp only [slice,mem_filter,mem_Ico,InBlock]

theorem prefix_decomp (D : ℕ → Prop) (T N : ℕ) :
    sumThrough D N ⊆ range (block T) ∪ (Icc T (ell N)).biUnion (slice D) := by
  intro n hn
  obtain ⟨hl,hd⟩ := mem_filter.mp hn
  apply mem_union.mpr
  by_cases h : n < block T
  · exact Or.inl (mem_range.mpr h)
  have he : T ≤ ell n := Nat.le_log_of_pow_le (by decide) (not_lt.mp h)
  have hp := (block_pos T).trans_le (not_lt.mp h)
  have hnN : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hl)
  exact Or.inr (mem_biUnion.mpr ⟨ell n,mem_Icc.mpr ⟨he,Nat.log_mono_right hnN⟩,
    mem_slice.mpr ⟨block_log hp,hd⟩⟩)

theorem prefix_le {D : ℕ → Prop} {T : ℕ} (hN : 0 < N) (hb : 0 ≤ b)
    (h : ∀ i ≥ T, ((slice D i).card : ℝ) ≤ (block i : ℝ)^b) :
    ((sumThrough D N).card : ℝ) ≤ (block T : ℝ) + ((ell N : ℝ) + 1) * (N : ℝ)^b := by
  let S := Icc T (ell N)
  have hu : ((S.biUnion (slice D)).card : ℝ) ≤ (S.card : ℝ) * (N:ℝ)^b := by
    refine biUnion_real_le _ _ ?_
    intro i hi
    obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
    have hu := (block_mono hiu).trans (block_log hN).1
    exact (h i hil).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) hb)
  have hc : S.card ≤ ell N + 1 := by unfold S; rw [Nat.card_Icc]; omega
  have he : ((sumThrough D N).card : ℝ) ≤
      ((range (block T)).card : ℝ) + ((S.biUnion (slice D)).card : ℝ) := by
    exact_mod_cast (card_le_card (prefix_decomp D T N)).trans (card_union_le _ _)
  rw [card_range] at he
  refine he.trans (add_le_add le_rfl (hu.trans ?_))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem ByBlock.prefix_nat {D : ℕ → Prop} (h : ByBlock (slice D) a) (ha : 0 ≤ a)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ((sumThrough D N).card : ℝ) ≤ (N:ℝ)^(a+η) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h (η/2) (by linarith))
  filter_upwards [ell_atTop.eventually (eventually_ge_atTop (block T + 3)),
    ell_atTop.eventually (poly_le_block_pow 2 (show 0 < η/2 by linarith)),
    eventually_gt_atTop 0] with N he hp hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hb : 0 ≤ a+η/2 := by linarith
  have h1 : (1:ℝ) ≤ (N:ℝ)^(a+η/2) := Real.one_le_rpow hN hb
  have h2 : (block T:ℝ) + (ell N:ℝ) + 1 ≤ (N:ℝ)^(η/2) := by
    refine le_trans ?_ (hp.trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (block_log hn).1) (by linarith)))
    have hh : (block T:ℝ) + 3 ≤ ell N := by exact_mod_cast he
    nlinarith [Nat.cast_nonneg (α := ℝ) (block T)]
  refine (prefix_le hn hb hT).trans ?_
  calc _
      ≤ ((block T:ℝ) + (ell N:ℝ) + 1) * (N:ℝ)^(a+η/2) := by
        linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (block T))]
    _ ≤ (N:ℝ)^(η/2) * (N:ℝ)^(a+η/2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < (N:ℝ)),show η/2+(a+η/2)=a+η by ring]

theorem ByBlock.sumThrough {D : ℕ → Prop} (h : ByBlock (slice D) a) (ha : 0 ≤ a) :
    UpTo (Arithmetic.sumThrough D) a := by
  intro η hη
  filter_upwards [tendsto_nat_floor_atTop.eventually (h.prefix_nat ha hη),
    eventually_ge_atTop 0] with Y hY hy
  exact hY.trans (Real.rpow_le_rpow (by positivity) (Nat.floor_le hy) (by linarith))

def Disagreement (n : ℕ) : Prop := ∃ m : ℕ, 2 ≤ m ∧ n ∈ exceptions m

theorem slice_disagreement (hm : 2 ≤ m) : slice Disagreement m = exceptions m := by
  ext n
  rw [mem_slice]
  constructor
  · rintro ⟨hn,t,_,ht⟩
    rwa [← hn.log_eq, (mem_exceptions.mp ht).1.log_eq]
  · exact fun h => ⟨(mem_exceptions.mp h).1,m,hm,h⟩

theorem through_le (h : ByBlock exceptions a) (ha : 0 ≤ a) : UpTo through a := by
  have hs : ByBlock (slice Disagreement) a := by
    intro η hη
    filter_upwards [eventually_ge_atTop 2,h η hη] with m hm h
    rwa [slice_disagreement hm]
  exact hs.sumThrough ha

end
end Arithmetic
