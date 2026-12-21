import Arithmetic.Optimize
import Arithmetic.Uniform

/-! Theorem 2. First a single bound with the onset uniform in request
and flag, then simultaneous estimates in a block and through a real cutoff. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

variable {c x : ℝ} {M K : ℕ → ℕ} {R : ℕ → Bool}

theorem Regime.gap_exponent (h : Regime M K x) (hc : ManyGaps M K R c) : c ≤ 1/8 := by
  by_contra! hbig
  have hc0 : 0 < c := by linarith
  have hx := h.nonzero hc hc0
  have hx' := h.forced_exponent hc
  have hh : 0 < min (1-x) (min (x*c/8) ((c-1/8)/2)) :=
    lt_min (by linarith) (lt_min (by positivity) (by linarith))
  obtain ⟨η,hη,he⟩ := exists_between hh
  obtain ⟨hη',he'⟩ := lt_min_iff.mp he
  obtain ⟨hη₂,hη₃⟩ := lt_min_iff.mp he'
  obtain ⟨b,σ,P,hb,_,hσ,hg⟩ := h.extract_group hc hx (show x < 1-η by linarith)
  have := hg.exponent (h.subseq hσ) hx hb hη hη' (by linarith)
  linarith

theorem per_request : PerRequest (1/8) := by
  by_contra h
  obtain ⟨c,hc,M,K,R,x,hr,he⟩ := counter_regime h
  exact (not_le_of_gt hc) (hr.gap_exponent he)

theorem block_eighth : ByBlock exceptions (1/8) := per_request.simultaneous

theorem through_eighth : UpTo through (1/8) := through_le block_eighth (by norm_num)

theorem holes_eighth : UpTo holesThrough (1/8) :=
  holes_le counts_eventually block_eighth (by norm_num)

theorem outside_exceptions :
    ∀ᶠ n : ℕ in atTop, n ∉ exceptions (ell n) →
      Decides (ell n) n ∧
      (∃ h : ℕ, IsGreatest {k | AtLeast n k false} h ∧ {k | 0 < k ∧ Exact n k false} = Set.Icc 1 h) ∧
      ∀ k : ℕ, 0 < k → AtLeast n k true → Exact n k true := by
  filter_upwards [ell_atTop.eventually simultaneous_decisions,eventually_gt_atTop 0] with n he hn
  intro h
  have hd := he n (block_log hn) h
  obtain ⟨t,ht⟩ := max_order_exists hn
  refine ⟨hd,⟨t,ht,hd.free_spectrum ht⟩,?_⟩
  intro k hk ho
  obtain ⟨h₁,h₂,h₃⟩ := hd k hk true
  exact h₃.mp (h₂.mp (h₁.mp ho))

theorem theorem_two :
    ByBlock exceptions (1/8) ∧ UpTo through (1/8) ∧ UpTo holesThrough (1/8) ∧
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, InBlock m n → n ∉ exceptions m → Decides m n :=
  ⟨block_eighth,through_eighth,holes_eighth,simultaneous_decisions⟩

end
end Arithmetic
