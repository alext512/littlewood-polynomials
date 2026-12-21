import Arithmetic.Spacings

/-! Divide the disagreements into groups sharing their first missing
prime. Each group has both an exact spacing rule and a common divisor. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def groupGaps (m k : ℕ) (r : Bool) (p : ℕ) (v : ℝ) :=
  (gaps m k r).filter fun n => FirstMissing m k n p v

def groupFactor (m k p : ℕ) (v : ℝ) :=
  primeProduct (common m k (ratio m k p) v)

variable {m k n p : ℕ} {a θ u v x : ℝ} {M K : ℕ → ℕ} {r : Bool}

theorem mem_group : n ∈ groupGaps m k r p v ↔ n ∈ gaps m k r ∧ FirstMissing m k n p v :=
  mem_filter

theorem groupFactor_pos (hm : Broad m) (hk : k ≤ cap m) (p : ℕ) (v : ℝ) :
    0 < groupFactor m k p v := primeProduct_pos (common_prime hm hk _ _)

theorem groupFactor_dvd (hm : Broad m) (hn : n ∈ groupGaps m k r p v) :
    groupFactor m k p v ∣ n :=
  (mem_group.mp hn).2.common_dvd hm (mem_gaps.mp (mem_group.mp hn).1).2.1

theorem groupFactor_stride (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) (hp : a ≤ ratio m k p) (v : ℝ) :
    groupFactor m k p v ∣ stride m k a := by
  have := hm.room.1
  apply primeProduct_dvd (common_prime hm hk _ _)
  exact fun q hq => (short_cut hm hk0 hk ha ha').keep q
    (common_short (by omega) k ha' hp v hq)

theorem group_trivial (hm : Broad m) (hk : k ≤ cap m) (r : Bool) (p : ℕ) (v : ℝ) :
    (groupFactor m k p v:ℝ) * (groupGaps m k r p v).card ≤ 2*(block m:ℝ) :=
  divisor_count (groupFactor_pos hm hk p v) fun _ hn =>
    ⟨(mem_gaps.mp (mem_group.mp hn).1).1,groupFactor_dvd hm hn⟩

theorem group_count (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) (hp : a ≤ ratio m k p) (r : Bool)
    (ht : ∀ N, FirstMissing m k N p v → Transfer m k a θ N) :
    (groupFactor m k p v:ℝ) * (groupGaps m k r p v).card ≤
      2*((stride m k a:ℝ) + sizeAt m θ) :=
  period_count (groupFactor_pos hm hk p v) (groupFactor_stride hm hk0 hk ha ha' hp v)
    (filter_subset _ _) (fun _ hn => groupFactor_dvd hm hn) (fun N hn => ht N (mem_group.mp hn).2)

theorem primeBand_card (hm : Room m) (hk : k ≤ cap m) (u v : ℝ) :
    (primeBand m k u v).card ≤ m^5 := by
  have hh : primeBand m k u v ⊆ Icc 1 (m^5) := by
    intro p hp
    have he := (mem_primeBand.mp hp).1
    exact mem_Icc.mpr ⟨(powers_primePow he).pos,full_size hm hk he⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hh

theorem largest_group (hm : Room m) (hk : k ≤ cap m) (r : Bool)
    (hp : ∀ n : ℕ, InBlock m n → ∃ p ∈ primeBand m k u v, FirstMissing m k n p v) :
    ∃ p ∈ primeBand m k u v,
      ((gaps m k r).card:ℝ) ≤ (m:ℝ)^5 * (groupGaps m k r p v).card := by
  have hx := block_pos m
  obtain ⟨q,hq,_⟩ := hp (block m) ⟨le_rfl,by omega⟩
  obtain ⟨p,hp',hmax⟩ := exists_max_image (primeBand m k u v)
    (fun p => (groupGaps m k r p v).card) ⟨q,hq⟩
  let G := fun p => groupGaps m k r p v
  have hs : gaps m k r ⊆ (primeBand m k u v).biUnion G := by
    intro n hn
    obtain ⟨d,hd,he⟩ := hp n (mem_gaps.mp hn).1
    exact mem_biUnion.mpr ⟨d,hd,mem_group.mpr ⟨hn,he⟩⟩
  refine ⟨p,hp',?_⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((biUnion_real_le _ G
    (a := (G p).card) (fun d hd => by exact_mod_cast hmax d hd)).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primeBand_card hm hk u v) (Nat.cast_nonneg _)

end
end Arithmetic
