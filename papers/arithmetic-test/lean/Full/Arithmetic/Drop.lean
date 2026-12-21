import Arithmetic.ShortModulus
import Arithmetic.ComponentShort
import Arithmetic.CompulsoryWeight

/-! Drop whole large prime factors from Jₐ, keeping each small component. -/
namespace Arithmetic.ContinuousTime
open Finset
noncomputable section

def retainedFor (m k J : ℕ) := (full m k).filter (· ∣ J)

structure Drop (m k : ℕ) (a : ℝ) (J : ℕ) : Prop where
  divides : J ∣ shortModulus m k a
  small : ∀ d ∈ short m k a, ¬Large m d.minFac → d ∣ J

variable {m n k J d p : ℕ} {a : ℝ}

theorem mem_retainedFor : d ∈ retainedFor m k J ↔ d ∈ full m k ∧ d ∣ J := mem_filter

theorem Drop.refl (m k : ℕ) (a : ℝ) : Drop m k a (shortModulus m k a) :=
  ⟨dvd_refl _,fun _ hd _ => dvd_lcm (f := id) hd⟩

theorem Drop.pos (h : Drop m k a J) : 0 < J :=
  Nat.pos_of_dvd_of_pos h.divides (short_modulus_pos _ _ _)

theorem Drop.le (h : Drop m k a J) (hs : Roster m k (short m k a)) :
    J ≤ stride m k a :=
  (Nat.le_of_dvd (short_modulus_pos _ _ _) h.divides).trans (short_modulus_le hs)

theorem Drop.large (h : Drop m k a J) (hd : d ∈ full m k) (hne : ¬d ∣ J) :
    Large m d.minFac := by
  by_contra hn
  exact hne (h.small d (mem_short.mpr ⟨hd,.inl hn⟩) hn)

theorem Drop.sub (h : Drop m k a J) (hm : Broad m) (hk : k ≤ cap m) :
    retainedFor m k J ⊆ short m k a := by
  intro d hd
  obtain ⟨hd,hh⟩ := mem_retainedFor.mp hd
  by_contra hn
  exact ((shorter_cut hm hk a).remove d hd hn).2 (hh.trans h.divides)

theorem Drop.cut (h : Drop m k a J) (hm : Broad m) (hk : k ≤ cap m) :
    Cut (full m k) (retainedFor m k J) J := by
  refine ⟨filter_subset _ _,fun _ hd => (mem_retainedFor.mp hd).2,fun p hp ht => ?_⟩
  have hn : ¬p ∣ J := fun hd => ht (mem_retainedFor.mpr ⟨hp,hd⟩)
  exact ⟨hm.lone hk (Subset.refl _) hp (h.large hp hn),hn⟩

theorem Drop.lcm (h : Drop m k a J) (hm : 2 ≤ m) (hk : 0 < k) :
    (retainedFor m k J).lcm id = J := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ hd => (mem_retainedFor.mp hd).2
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i hp hi
  by_cases he : i = 0
  · rw [he,pow_zero]; exact one_dvd _
  have hd := hp.isPrimePow.pow he
  have hs := Component.Complete.short_list (k:=k) hm hk a
  obtain ⟨d,h₁,h₂⟩ := pp_lcm hs.power hd (hi.trans h.divides)
  have he' := hs.below d h₁ _ h₂ hd.ne_one
  exact dvd_lcm (f := id) (mem_retainedFor.mpr ⟨short_sub _ _ _ he',hi⟩)

theorem Drop.missing_iff (h : Drop m k a J) (hm : Broad m) (hk : k ≤ cap m) :
    p ∈ missing n (full m k) (retainedFor m k J) ↔
      p.Prime ∧ Large m p ∧ p ∈ full m k ∧ ¬p ∣ J ∧ ¬p ∣ n := by
  rw [missing,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨⟨hp,ht⟩,hn⟩
    obtain ⟨hl,hd⟩ := (h.cut hm hk).remove p hp ht
    have hh := h.large hp hd
    rw [hl.prime.minFac_eq] at hh
    exact ⟨hl.prime,hh,hp,hd,hn⟩
  · rintro ⟨_,_,hp,hd,hn⟩
    exact ⟨⟨hp,fun ht => hd (mem_retainedFor.mp ht).2⟩,hn⟩

theorem cut_recovers {s : Finset ℕ} (h : Cut (full m k) s J) :
    retainedFor m k J = s := by
  ext d
  rw [mem_retainedFor]
  exact ⟨fun ⟨hp,hd⟩ => of_not_not fun hh => (h.remove _ hp hh).2 hd,
    fun hd => ⟨h.sub hd,h.keep _ hd⟩⟩

theorem Drop.factor (h : Drop m k a J) (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m) :
    shortModulus m k a = (∏ p ∈ short m k a \ retainedFor m k J, p) * J := by
  let t := retainedFor m k J
  have ht : t ⊆ short m k a := h.sub hm hk
  have hf : t ⊆ full m k := ht.trans (short_sub _ _ _)
  have he (u : Finset ℕ) (hu : u ⊆ short m k a \ t) :
      (u ∪ t).lcm id = (∏ p ∈ u, p) * J := by
    induction u using Finset.induction_on with
    | empty =>
      have := hm.room.1
      simpa only [empty_union,prod_empty,one_mul] using h.lcm (by omega) hk0
    | @insert p u hp ih =>
      have hu' := (subset_insert p u).trans hu
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hu (mem_insert_self _ _))
      have hl := ((h.cut hm hk).remove p (short_sub _ _ _ h₁) h₂).1
      have hh : u ∪ t ⊆ full m k :=
        union_subset ((hu'.trans sdiff_subset).trans (short_sub _ _ _)) hf
      have hc := hl.prime.coprime_iff_not_dvd.mpr
        (hl.avoids (fun _ hd => powers_primePow hd) hh (by simp [hp,h₂]))
      rw [insert_union,lcm_insert,prod_insert hp]
      change Nat.lcm p _ = _
      rw [hc.lcm_eq_mul,ih hu',mul_assoc]
  simpa only [sdiff_union_of_subset ht] using (he _ (Subset.refl _))

end
end Arithmetic.ContinuousTime
