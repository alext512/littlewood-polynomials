import Arithmetic.GridProbability
import Arithmetic.Uniform

/-! A second derivation of the uniform theorem, using the paper's columns,
mode budget and close-row statements throughout the sign-counting step. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial Fourier
open scoped Classical
noncomputable section

variable {m n k b : ℕ} {a : ℝ} {w : ℕ → ℝ} {G H : ℤ[X]} {r : Bool}

theorem count_ready (hm : Regular m) (he : energyBound m ≤ Real.exp (width m))
    (hs : Roster m k (retained m k a)) (hn : InBlock m (b+b)) (ha : Allowed m a)
    (hc : CloseGrid m (b+b) k a) (h : Ready m (b+b) k r a G H w) :
    Many m (b+b) k r a G := by
  let Q := LocalFourier.modulus m k
  let R := rowCount m k (retained m k a)
  have hQ : 0 < Q := LocalFourier.modulus_pos _ _
  have hb : (R:ℝ) * Real.log (Q:ℝ) ≤ energyBound m := by
    have hh : 1 + (R:ℝ) * Real.log (Q:ℝ) ≤ modeCost m k (retained m k a) :=
      LocalFourier.size_ge _ hQ
    linarith [modeCost_bound hm hs,modeCost_pos m k (retained m k a)]
  have hcost : Real.log 4 + R * Real.log (Q:ℝ) + (block m:ℝ)^eps m ≤
      delta m a / 2 * b / 2 :=
    (add_le_add_right (add_le_add_left hb _) _).trans (realize_cost hm.room hn ha he)
  have hH := h.lift.1.trans_lt (show b+b-1 < b+b by have := hn.pos; omega)
  have hk : (X-1)^k ∣ orderPoly m k := dvd_mul_right _ _
  have hδ := div_pos (delta_pos m a) (by norm_num : (0:ℝ) < 2)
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

theorem counts : ∀ᶠ m : ℕ in atTop, CountsAt m := by
  filter_upwards [regular_eventually,width_energy,lemma_two,prepared_eventually] with m hm he hc ht
  intro n k r hn hk a ha G h
  obtain ⟨b,rfl⟩ := h.even
  obtain ⟨H,w,hp⟩ := ht _ _ _ hn _ ha _ h
  exact count_ready hm he (ordinary_roster hm.room hk h.2.1 ha.1 (ha.2.trans (by norm_num)))
    hn ha (hc _ _ hn hk h.2.1 a ha) hp

theorem theorem_one :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → ∀ a, Allowed m a →
      (AtLeast n k r → Box m n k r a 1) ∧
      (Box m n k r a (1-margin m a) → Exact n k r) ∧
      (∀ G, Success m n k r a (1-margin m a) G → Realizations m n k r a G) := by
  filter_upwards [necessity,counts] with m ho hi
  intro n k r hn hk a ha
  exact ⟨fun h => ho n k r hn hk h a,hi.sufficient hn ha,
    fun G h => (hi n k r hn hk a ha G h).realizations hn.pos⟩

end
end Arithmetic.Grid
