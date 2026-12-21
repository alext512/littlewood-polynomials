import Sw.Frames

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def Frame.evens (s : Frame) := s.tests.filter fun v => v.1=2
def Frame.odds (s : Frame) := s.tests.filter fun v => v.1≠2 ∧ 0 < s.start v
def Frame.tax (s : Frame) := ∑ v ∈ s.evens, (idx v).totient*s.start v

variable {s : Frame} {v : Tag} {y T r : ℕ}

theorem Frame.even_card (s : Frame) : s.evens.card ≤ s.x := by
  have inj : Set.InjOn (Prod.snd : Tag → ℕ) s.evens := by
    intro x hx z hz e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) e
  have sub : s.evens.image Prod.snd ⊆ range s.x := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
  have b := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at b

theorem Frame.tax_le (s : Frame) : s.tax ≤ s.x*(2*s.U) := by
  calc
    _ ≤ ∑ _ ∈ s.evens, 2*s.U := by
      exact sum_le_sum fun v hv =>
        le_trans (Nat.mul_le_mul_left _ (s.decrease v)) (Frame.margin (mem_filter.mp hv).1)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ s.even_card

theorem Frame.start_le (hv : v ∈ s.tests) : s.start v ≤ 2*s.U :=
  (s.decrease v).trans ((Nat.le_mul_of_pos_left _
    (Nat.totient_pos.mpr (idx_pos hv))).trans (Frame.margin hv))

theorem even_layer (hv : v ∈ s.evens) :
    reduce 2 (factor v) = (X-1)^(idx v).totient := by
  have e := (mem_filter.mp hv).2
  have w := (red_zero 2 _).mpr (phi_shift Nat.prime_two v.2)
  rw [map_sub,map_pow,sub_eq_zero] at w
  rw [factor,idx,e,w]
  simp [reduce]

theorem Frame.split_mult (s : Frame) :
    s.mult s.start = (∏ v ∈ s.evens, factor v^s.start v) *
      (∏ v ∈ s.odds, factor v^s.start v) := by
  rw [Frame.evens,Frame.odds,prod_filter,prod_filter,←prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases a : v.1 = 2
  · simp [a]
  · by_cases b : 0 < s.start v
    · simp [a,b]
    · simp [a,Nat.eq_zero_of_not_pos b]

theorem Frame.even_prod (s : Frame) :
    reduce 2 (∏ v ∈ s.evens, factor v^s.start v) = (X-1)^s.tax := by
  rw [map_prod,Frame.tax,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun v hv => ?_
  rw [map_pow,even_layer hv,← pow_mul]

theorem Frame.odd_dvd (fit : ∀ v ∈ s.odds, idx v ∣ y)
    (py : 0 < y) (high : 2*s.U ≤ T) :
    (∏ v ∈ s.odds, factor v^s.start v) ∣ layer y 1 ^ T := by
  have h : s.odds.image idx ⊆ y.divisors.erase 1 := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_divs py).mpr ⟨(mem_band.mp (test_band (mem_filter.mp hv).1)).1,fit v hv⟩
  have b : layer y 1 = ∏ i ∈ y.divisors.erase 1, phi i := by
    unfold phi
    rw [prod_cyclotomic_eq_geom_sum py]
    simp [layer]
  have sub : (∏ v ∈ s.odds, factor v) ∣ layer y 1 := by
    rw [b]
    have w := prod_dvd_prod_of_subset (f:=phi) _ _ h
    have inj : Set.InjOn idx s.odds := s.unique.mono (filter_subset _ _)
    rw [prod_image inj] at w
    exact w
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd sub T)
  rw [← prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun v hv => pow_dvd_pow _
    ((Frame.start_le (mem_filter.mp hv).1).trans high)

end
end Shortest.Frequency
