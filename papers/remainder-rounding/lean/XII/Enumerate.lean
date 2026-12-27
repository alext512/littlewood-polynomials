import XII.Unconditional
import XII.Dyadic

/-! Finite natural-number implementations of both lists and of the least successful stopping parameter. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Topology
section
namespace Compute

/-- All input comparisons in (7) and (8) use only natural arithmetic. -/
def index (n k d : ℕ) :=
  ((range (k+1)).filter fun j =>
    n^(j*d.totient) < d.minFac^k*j.factorial^d.totient).sup id

def pairCheck (n k P Q : ℕ) : Bool :=
  decide (IsPrimePow P ∧ IsPrimePow Q ∧ P.minFac ≠ Q.minFac ∧
    (2*k)^(P.totient*Q.totient) ≤
      Q.minFac^(index n k P*P.totient)*P.minFac^(index n k Q*Q.totient))

def mixedCheck (n k d : ℕ) : Bool :=
  decide (∃ P ≤ 4*k, ∃ Q ≤ 4*k, d=P*Q ∧ pairCheck n k P Q = true)

def count (n k d : ℕ) : ℕ :=
  if d = 1 then k else if IsPrimePow d then
    if (2*k)^d.totient ≤ d.minFac^k then
      if index n k d = 0 then 1 else index n k d + 2 else 0
  else if mixedCheck n k d then 1 else 0

def profile (n k d : ℕ) := if d = 1 then k+1 else count n k d

def degreeB (n k : ℕ) := ∑ d ∈ Icc 1 (4*k), profile n k d * d.totient

def goodD (n k D : ℕ) : Bool :=
  decide (2 ≤ D ∧ degreeB n k ≤ D ∧
    (∀ d ≤ 4*k, D < d → profile n k d = 0) ∧
    (1+2*(D+1)*F167.capC (degreeB n k) D)^(degreeB n k) < 2^D)

def options (n k : ℕ) :=
  (Icc 1 ((2*k)^24)).filter fun D => D = 2^Nat.clog 2 D ∧ goodD n k D = true

def chooseD (n k : ℕ) :=
  let S := options n k
  if h : S.Nonempty then S.min' h else 0

variable {n k P Q d D : ℕ}

theorem index_eq (hn : 0 < n) (hd : IsPrimePow d) : index n k d = b n k d :=
  (b_integer hn hd k).symm

theorem pair_iff (hk : 0 < k) (hn : k < n) :
    pairCheck n k P Q = true ↔ Pair P Q ∧ level k ≤ mix n k P Q := by
  rw [pairCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨hl,hr,he,hc⟩
    have hp : Pair P Q := ⟨hl,hr,he⟩
    rw [index_eq (hk.trans hn) hl,index_eq (hk.trans hn) hr] at hc
    exact ⟨hp,(mixed_integer hk hp _).mpr hc⟩
  rintro ⟨hp,hu⟩
  refine ⟨hp.left,hp.right,hp.diff,?_⟩
  rw [index_eq (hk.trans hn) hp.left,index_eq (hk.trans hn) hp.right]
  exact (mixed_integer hk hp _).mp hu

theorem mixed_iff (hk : 0 < k) (hn : k < n) :
    mixedCheck n k d = true ↔ Mixed n k d := by
  rw [mixedCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨P,_,Q,_,e,h⟩
    obtain ⟨hp,hu⟩ := (pair_iff hk hn).mp h
    exact ⟨P,Q,hp,e,hu⟩
  rintro ⟨P,Q,hp,e,hu⟩
  exact ⟨P,raw_part hk hn hp hu,
    Q,raw_part hk hn hp.swap (hu.trans_eq (mix_comm _ _ _ _)),
    e,(pair_iff hk hn).mpr ⟨hp,hu⟩⟩

theorem count_eq (hk : 0 < k) (hn : k < n) (d : ℕ) : count n k d = copies n k d := by
  by_cases e : d = 1
  · simp [e,count]
  rw [count,copies,if_neg e,if_neg e]
  by_cases hd : IsPrimePow d
  · simp only [if_pos hd,pureCount,← pure_integer hk hd,index_eq (hk.trans hn) hd]
  rw [if_neg hd,if_neg hd]
  have := mixed_iff (d:=d) hk hn
  split_ifs <;> first | rfl | tauto

theorem profile_eq (h : Range n k) : profile n k = raised n k := by
  funext d
  rw [profile,raised,count_eq h.pos h.order]

theorem degree_eq (h : Range n k) : degreeB n k = F167.rankB (raised n k) := by
  rw [F167.rankB,h.support.finite_product,layer_degree,degreeB,profile_eq h]

theorem good_iff (h : Range n k) :
    goodD n k D = true ↔ F167.Fits (raised n k) D := by
  rw [goodD,decide_eq_true_eq,degree_eq h,profile_eq h]
  refine ⟨?_,fun hh => ⟨hh.two,hh.rank,fun d _ hd => hh.cover d hd,hh.strict⟩⟩
  rintro ⟨hd,hr,hc,hu⟩
  refine ⟨hd,hr,?_,hu⟩
  intro t ht
  by_cases he : 4*k < t
  · exact h.support _ he
  exact hc t (by omega) ht

theorem choose_eq (h : Range n k) : chooseD n k = lengthD n k := by
  obtain ⟨hf,⟨j,hj⟩,hmin⟩ := F167.firstD_spec ⟨_,h.support⟩ h.rank_pos
  have he : lengthD n k = 2^j := hj
  have hh : lengthD n k ∈ options n k := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := h.fits.two; omega,h.D_le⟩,?_,
      (good_iff h).mpr hf⟩
    apply le_antisymm (Nat.le_pow_clog (by decide) _)
    exact (Nat.pow_le_pow_right (by decide)
      ((Nat.le_pow_iff_clog_le (by decide)).mp he.le)).trans he.ge
  have hu : (options n k).Nonempty := ⟨_,hh⟩
  simp only [chooseD,dif_pos hu]
  refine le_antisymm (min'_le _ _ hh) ?_
  obtain ⟨_,hv,hw⟩ := mem_filter.mp (min'_mem _ hu)
  exact (hmin _ (hv ▸ (good_iff h).mp hw)).trans hv.ge

end Compute

end
end XII
