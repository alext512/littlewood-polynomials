import Arithmetic.ProductTargets

/-! Exact hypotheses for the correction. The actual sum of the sup bounds
may be used in (52), independently of the estimate used to construct them. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Polynomial
noncomputable section

def missing (n : ℕ) (s t : Finset ℕ) := (s \ t).filter fun p => ¬p ∣ n

structure Matches (m n k : ℕ) (s t : Finset ℕ) (H : ℤ[X]) (g : ℕ → ℕ → ℝ) : Prop where
  dividing : ∀ p ∈ s \ t, p ∣ n → ∀ z : ℂ, IsPrimitiveRoot z p →
    ∀ i ≤ mult m k p, required m n k H z i = 0
  other : ∀ p ∈ missing n s t, ∀ z : ℂ, IsPrimitiveRoot z p →
    residueMean p (g p) z = required m n k H z 0

def fullCost (n J k : ℕ) (D : Finset ℕ) (E : ℝ) :=
  E + (pairCost n J k D + J * quadCost k / n) + J / (n:ℝ) / 2

variable {m n J k : ℕ} {s t : Finset ℕ} {H : ℤ[X]} {F : Profile}
  {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {ρ δ E : ℝ} {r : Bool}

theorem quad_nonneg (k : ℕ) : 0 ≤ quadCost k := by
  unfold quadCost slopeBound bound
  positivity

theorem pair_nonneg (n J k : ℕ) (D : Finset ℕ) : 0 ≤ pairCost n J k D := by
  unfold pairCost shiftCost slopeBound bound
  positivity

theorem Plan.all_moments (h : Plan n J (s \ t) (missing n s t) F g A ρ)
    (hs : Roster m k s) (hc : Cut s t J)
    (hpar : (orderPoly m k).map modTwo ∣ ones F₂ n)
    (hf : Approximation m n k J t H F E) (he : 0 ≤ E) (hg : Matches m n k s t H g)
    (z : ℂ) (i : ℕ) (hi : Sampled m k s z i) :
    ‖required m n k H z i -
      observed n (averaged n J (s \ t) (missing n s t) F g) z i‖ ≤ fullCost n J k (s \ t) E := by
  obtain ⟨d,hd,hz,hi⟩ := hi
  have hw := hz.norm'_eq_one (hs.index hd).ne'
  have hk := Nat.le_of_lt_succ (hi.trans_le (depth_le m k d))
  have hq : 0 ≤ J * quadCost k / n := by have := quad_nonneg k; positivity
  have hj : 0 ≤ J / (n:ℝ) / 2 := by positivity
  unfold fullCost
  by_cases hd' : d ∈ insert 1 t
  · have hr := h.retained hk (fixed hc.keep hd' hz.pow_eq_one) hw
    rw [norm_sub_rev] at hr
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hf _ _ ⟨d,hd',hz,hi⟩) hr).trans (le_add_of_nonneg_right hj))
  have hd0 : d ∈ s \ t := by
    simp only [mem_insert,not_or] at hd' hd
    exact mem_sdiff.mpr ⟨hd.resolve_left hd'.1,hd'.2⟩
  have hl := (hc.remove d (mem_sdiff.mp hd0).1 (mem_sdiff.mp hd0).2).1
  rw [Grid.depth,if_neg hl.prime.ne_one] at hi
  have hdi := Nat.le_of_lt_succ hi
  rw [norm_sub_rev]
  by_cases hdv : d ∣ n
  · have hr : d ∉ missing n s t := fun e => (mem_filter.mp e).2 hdv
    rw [hg.dividing d hd0 hdv z hz i hdi,sub_zero]
    linarith only [h.removed hk hd0 hz hr,he,hq,hj]
  · have hr : d ∈ missing n s t := mem_filter.mpr ⟨hd0,hdv⟩
    have hi0 := Nat.eq_zero_of_le_zero (hdi.trans_eq (hl.missing hs hdv hpar))
    subst i
    rw [← hg.other d hr z hz]
    linarith only [h.matching hr hz k,he,hq]

theorem fifty_two (hm : Regular m) (hm' : 32768 ≤ m) (hn : m^36 ≤ n)
    (hs : Roster m k s) (hc : Cut s t J)
    (ha : Admissible n r (orderPoly m k) (listPoly s) H)
    (hf : Approximation m n k J t H F E) (he : 0 ≤ E)
    (h : Plan n J (s \ t) (missing n s t) F g A ρ) (hg : Matches m n k s t H g)
    (hcost : δ + 336*(m:ℝ)^10*fullCost n J k (s \ t) E ≤ ρ/2) :
    Feasible n r (orderPoly m k) (listPoly s) H (1-δ) := by
  have hp : 0 ≤ fullCost n J k (s \ t) E := by
    have := quad_nonneg k
    have := pair_nonneg n J k (s \ t)
    unfold fullCost
    positivity
  obtain ⟨u,hb,hu⟩ := repair hm hm' hs hn hp (fun j _ => h.averaged_bound j)
    (h.all_moments hs hc ha.1.dvd hf he hg)
  exact ⟨ha,u,fun j hj => (hb j hj).trans (by linarith only [hcost]),hu⟩

end
end Arithmetic.ContinuousTime
