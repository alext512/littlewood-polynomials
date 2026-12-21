import Arithmetic.ProbabilityLoss

/-! Theorem 1 with the manuscript rows, the recurrence resolved at
the original cutoff, Legendre interpolation and strict probability.
The guard term 1 even gives a strict inequality for the count. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial Fourier
open scoped Classical
noncomputable section

variable {m b k : ℕ} {a : ℝ} {w : ℕ → ℝ} {G H : ℤ[X]} {r : Bool}

theorem count_strict (hm : Regular m) (he : energyBound m ≤ Real.exp (width m))
    (hs : Roster m k (retained m k a)) (hn : InBlock m (b+b)) (ha : Allowed m a)
    (hc : CloseGrid m (b+b) k a) (h : Ready m (b+b) k r a G H w) :
    Real.exp ((block m:ℝ)^eps m) < ((witnesses m (b+b) k r a G).card:ℝ) := by
  have hQ := LocalFourier.modulus_pos m k
  have hcost := strong_cost hm he hs hn ha
  have hH := h.lift.1.trans_lt (show b+b-1 < b+b by have := hn.pos; omega)
  have hk : (X-1)^k ∣ orderPoly m k := dvd_mul_right _ _
  have hδ := div_pos (delta_pos m a) (by norm_num : (0:ℝ) < 2)
  refine lt_of_lt_of_le (Real.exp_lt_exp.mpr (lt_add_one ((block m:ℝ)^eps m))) ?_
  cases r
  · have hp := full_probability hs hn hc h
    rw [reciprocal_cost] at hp
    have hl := count_asymmetric hQ hδ (w := restrictTo (b+b) w)
      (fun j => h.small j j.isLt) hp.le (by positivity) hcost k
    refine hl.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro f hf
    obtain ⟨hf,ha'⟩ := mem_asymmetric.mp hf
    have hd := (hit_iff hs hH f).mp (mem_hits.mp hf)
    exact mem_filter.mpr ⟨mem_univ _,h.lift.readout hk h.next hd (by simp [ha'])⟩
  · have hp := paired_probability hs hn hc h
    rw [reciprocal_cost] at hp
    have hl := count_all hQ hδ (w := restrictTo b w)
      (fun j => h.small j (by omega)) hp.le hcost
    refine hl.trans (Nat.cast_le.mpr (card_le_card_of_injOn (paired k) ?_ (paired_inj k).injOn))
    intro f hf
    have hd := (folded_hit_iff hs hH (h.lift.meets hn.pos rfl) f).mp (mem_hits.mp hf)
    exact mem_filter.mpr ⟨mem_univ _,h.lift.readout hk h.next hd (by simp [paired_reflects])⟩

theorem strict_uniform :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → ∀ a, Allowed m a →
      ∀ G, Success m n k r a (1-margin m a) G →
        Real.exp ((block m:ℝ)^eps m) < ((witnesses m n k r a G).card:ℝ) := by
  filter_upwards [regular_eventually,width_energy,resolved_close,Legendre.prepared] with m hm he hc ht
  intro n k r hn hk a ha G h
  obtain ⟨b,rfl⟩ := h.even
  obtain ⟨H,w,hp⟩ := ht _ _ _ hn _ ha _ h
  exact count_strict hm he (ordinary_roster hm.room hk h.2.1 ha.1 (ha.2.trans (by norm_num)))
    hn ha (hc _ _ hn hk h.2.1 a ha) hp

theorem manuscript_one :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → ∀ a, Allowed m a →
      (AtLeast n k r → Box m n k r a 1) ∧
      (Box m n k r a (1-margin m a) → Exact n k r) ∧
      (∀ G, Success m n k r a (1-margin m a) G → Realizations m n k r a G) := by
  filter_upwards [necessity,strict_uniform] with m ho hi
  have h : CountsAt m := fun n k r hn hk a ha G hg => (hi n k r hn hk a ha G hg).le
  intro n k r hn hk a ha
  exact ⟨fun he => ho n k r hn hk he a,h.sufficient hn ha,
    fun G hg => (h n k r hn hk a ha G hg).realizations hn.pos⟩

end
end Arithmetic.Grid
