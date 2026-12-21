import Sw.Peers

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r n : ℕ} {s : Frame}

theorem geo_price (hp : 0 < p) (j : ℕ) :
    (p-1) * (∑ i ∈ range j, p^i) = p^j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,mul_add,ih,Nat.sub_mul,one_mul,pow_succ']
    have := pow_pos hp j
    have := Nat.le_mul_of_pos_left (p^j) hp
    omega

theorem Frame.lower_card (s : Frame) (v : Tag) :
    ((s.other v).filter (fun w => w.2 < v.2)).card ≤ v.2 := by
  let I := (s.other v).filter fun w => w.2 < v.2
  have g : Set.InjOn (Prod.snd : Tag → ℕ) I := fun _ h _ a =>
    s.other_inj v (mem_filter.mp h).1 (mem_filter.mp a).1
  rw [← card_image_of_injOn g,← card_range v.2]
  apply card_le_card
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (mem_filter.mp hw).2

def Frame.above (s : Frame) (v : Tag) := (s.other v).filter fun w => v.2 < w.2

theorem Frame.upper_sum (hv : v ∈ s.tests) (e : v.1=s.P) :
    (v.1-1) * (∑ w ∈ s.above v, s.count w) ≤ s.start v := by
  have a : ∀ w ∈ s.above v, w.1=s.P ∧ w.2 ≤ s.m := by
    intro w hw
    obtain ⟨h,_⟩ := mem_filter.mp hw
    obtain ⟨x,f⟩ := mem_filter.mp h
    exact ⟨f.trans e,(Frame.member.mp (mem_erase.mp x).2).2.2 (f.trans e)⟩
  let u := fun w : Tag => s.m-w.2
  have g : Set.InjOn u (s.above v) := by
    intro w h x k eq
    obtain ⟨a1,a2⟩ := a w h
    obtain ⟨b1,b2⟩ := a x k
    unfold u at eq
    exact Prod.ext (a1.trans b1.symm) (by omega)
  have sub : (s.above v).image u ⊆ range (s.m-v.2) := by
    intro i hi
    obtain ⟨w,h,rfl⟩ := mem_image.mp hi
    have := (a w h).2
    have := (mem_filter.mp h).2
    unfold u
    exact mem_range.mpr (by omega)
  have he : (∑ w ∈ s.above v, s.count w) =
      ∑ i ∈ (s.above v).image u, s.P^i := by
    rw [sum_image g]
    refine sum_congr rfl fun w hw => ?_
    have m := s.first_count (a w hw).2
    rwa [show tag s.P w.2 = w from Prod.ext (a w hw).1.symm rfl] at m
  have k := s.first_count ((Frame.member.mp hv).2.2 e)
  rw [show tag s.P v.2 = v from Prod.ext e.symm rfl] at k
  rw [he,e,Frame.start,if_pos (show s.Free v from .inl e),k,←geo_price s.pr.pos]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)

theorem Frame.special_cost (hv : v ∈ s.tests) (e : v.1=s.P) (r : ℕ) :
    Tuned s v r (up r (idx v).totient + v.2*s.count v) := by
  let g := fun w : Tag => (if w.2<v.2 then s.count v else 0) + (if v.2<w.2 then s.count w else 0)
  have hp := (Frame.member.mp hv).1
  have test (w : Tag) (a : w ∈ s.other v) :
      LocalDiv (idx v) (factor w ^ s.count w) (C (v.1:ℤ)^g w) := by
    obtain ⟨b,c⟩ := mem_filter.mp a
    have hw := (mem_erase.mp b).2
    rcases lt_or_gt_of_ne (Frame.other_lt a).2 with lt|lt
    · simp only [g,if_pos lt,if_neg (not_lt.mpr lt.le),add_zero]
      have he : idx w * s.count w = idx v * s.count v := by
        rw [Frame.count,if_pos (c.trans e),Frame.count,if_pos e,
          Nat.mul_div_cancel' (index_divides hw (c.trans e)),Nat.mul_div_cancel' (index_divides hv e)]
      rw [idx,c] at he
      rw [factor,show idx w=v.1^(w.2+1) by rw [idx,c]]
      exact lower_price hp rfl lt he
    · simp only [g,if_pos lt,if_neg (not_lt.mpr lt.le),zero_add,factor,idx,c]
      exact (upper_phi hp rfl lt).pow _
  have h := Frame.rest_cost hv r test
  unfold g at h
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,smul_eq_mul,←add_assoc,pow_add] at h
  refine h.trans ((LocalDiv.of_dvd _ (pow_dvd_pow _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (s.lower_card v)) _))).mul ?_)
  exact top_split hp rfl (Frame.upper_sum hv e)

end
end Shortest.Frequency
