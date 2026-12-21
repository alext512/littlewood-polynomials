import Arithmetic.PairCorrection
import Arithmetic.Charge

/-! Simultaneous construction of all corrections for a given short class. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Polynomial
noncomputable section

def amplitude (m k p : ℕ) := (m:ℝ)^16 * sizeAt m (ratio m k p - 1)
def expense (m k n : ℕ) (s t : Finset ℕ) := ∑ p ∈ missing n s t, amplitude m k p
def allowance (m : ℕ) (U : ℝ) := (m:ℝ)^21 * U / block m

variable {m n J k : ℕ} {s t : Finset ℕ} {G H : ℤ[X]} {F : Profile}
  {ρ δ E U : ℝ} {r : Bool}

theorem count_subset (hs : Roster m k s) {D : Finset ℕ} (ht : D ⊆ s) : D.card ≤ m^5 := by
  have hh : D ⊆ Icc 1 (m^5) := by
    intro d hd
    exact mem_Icc.mpr ⟨(hs.primePow (ht hd)).pos,
      extra_le hs.room.1 hs.room.2.1 hs.bound (hs.sub (ht hd))⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hh

theorem amplitude_eq (hm : 0 < m) (k p : ℕ) :
    amplitude m k p = (m:ℝ)^16 * Real.exp (score k p) / block m := by
  rw [amplitude,← sizeAt_one m,sizeAt,sizeAt,ratio,sub_mul,one_mul,
    div_mul_cancel₀ _ (scale_pos hm).ne',Real.exp_sub,mul_div_assoc]

theorem affordable (hs : Roster m k s) (h : Affordable k n s t U) :
    expense m k n s t ≤ allowance m U := by
  have hc := count_subset hs (D := missing n s t)
    (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1)
  have hc' : ((missing n s t).card:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast hc
  have hu := h.1
  refine (sum_le_card_nsmul _ _ ((m:ℝ)^16 * U / block m) ?_).trans ?_
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    rw [amplitude_eq ((show 0 < 64 by decide).trans_le hs.room.1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.2 _ ha hb hp') (by positivity)) (by positivity)
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by unfold allowance; ring)

theorem choose_profiles (hs : Roster m k s) (hn : InBlock m n) (hc : Cut s t J)
    (hh : ∀ p ∈ s, p ∉ t → Restored m k n p H) :
    ∃ g, Matches m n k s t H g ∧ Residues.Centered (missing n s t) g ∧
      ∀ p ∈ missing n s t, ∀ j < p, |g p j| ≤ amplitude m k p := by
  have ht : ∀ p : ℕ, ∃ f : ℕ → ℝ, p ∈ missing n s t →
      (∀ j, |f j| ≤ amplitude m k p) ∧ (∑ j ∈ range p, f j) = 0 ∧
      ∀ z : ℂ, IsPrimitiveRoot z p → residueMean p f z = required m n k H z 0 := by
    intro p
    by_cases hp : p ∈ missing n s t
    · obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨g,_,hg⟩ := (hh p h₃ h₄).profile (hc.remove p h₃ h₄).1 hs hn h₂
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose g hg using ht
  refine ⟨g,⟨?_,fun p hp => (hg p hp).2.2⟩,?_,fun p hp j _ => (hg p hp).1 j⟩
  · intro p hp hd z hz i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have hv := (hh p ha hb).vanish (hc.remove p ha hb).1 hs hd hz
    rw [required,datum,L_degree]
    have he : ∀ j ∈ range (i+1), pair ((orderPoly m k * H).map toC) z j = 0 :=
      fun j hj => hv j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hi)
    rw [sum_eq_zero (fun j hj => by rw [he j hj,mul_zero]),zero_div]
  · intro p hp
    rw [Residues.mean,(hg p hp).2.1,zero_div]

theorem assemble (hs : Roster m k s) (hn : InBlock m n) (hc : Cut s t J)
    (hJ : 0 < J) (hJn : J ≤ n) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hb : Bounded J F (1-ρ))
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (he : expense m k n s t ≤ slack J F/2) :
    ∃ H g, Admissible n r (orderPoly m k) (listPoly s) H ∧ listPoly t ∣ G - H ∧
      Plan n J (s \ t) (missing n s t) F g (amplitude m k) ρ ∧ Matches m n k s t H g := by
  obtain ⟨H,hH,hc',hh⟩ := hs.glue hn hc.sub (fun p hp ht => (hc.remove p hp ht).1) ha
  obtain ⟨g,hg,hg',hg''⟩ := choose_profiles hs hn hc hh
  refine ⟨H,g,hH,hc',⟨hJ,hJn,?_,?_,filter_subset _ _,hg',⟨hg'',he⟩,hr,hr',hb⟩,hg⟩
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
    exact (hc.remove p hp ht).1.prime
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hd⟩ := hc.remove p hp ht
    exact (hl.prime.coprime_iff_not_dvd.mpr hd).symm

theorem restore (hm : Regular m) (hm' : 32768 ≤ m) (hn : InBlock m n) (hn' : m^36 ≤ n)
    (hs : Roster m k s) (hc : Cut s t J) (hJ : 0 < J) (hJn : J ≤ n)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hb : Bounded J F (1-ρ))
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hf : Approximation m n k J t G F E) (he : 0 ≤ E)
    (hslot : expense m k n s t ≤ slack J F/2)
    (hcost : δ + 336*(m:ℝ)^10*fullCost n J k (s \ t) E ≤ ρ/2) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) ∧ listPoly t ∣ G - H := by
  obtain ⟨H,g,hH,hh,hp,hg⟩ := assemble hs hn hc hJ hJn hr hr' hb ha hslot
  exact ⟨H,fifty_two hm hm' hn' hs hc hH (hf.change hs hc.sub hh) he hp hg hcost,hh⟩

end
end Arithmetic.ContinuousTime
