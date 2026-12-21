import Sw.Combine

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W M D R : ℕ} {F G H : ℤ[X]} {v w : Tag} {s : Frame}
variable {I : Finset Tag} {pay : Tag → ℕ}

theorem cancel_factors (hd : 0 < d) (he : 0 < e) (ne : e ≠ d)
    (div : phi d^a ∣ phi e^b*F) : phi d^a ∣ F := by
  obtain ⟨⟨T,ht⟩,pos⟩ := choice hd he ne b
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [point hd hz,map_sub,aeval_C,sub_eq_zero] at ht
  have x : aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (phi e^b) ≠ 0 := by
    intro g
    rw [map_mul,g,zero_mul] at ht
    exact (show (price d e b:ℂ) ≠ 0 from by exact_mod_cast pos.ne') (by simpa using ht)
  apply power_cancel (L:=phi e^b) (r:=1) (cyclotomic.monic d ℤ).ne_zero _ (by simpa using div)
  intro G h
  rw [point hd hz,map_mul] at h
  exact (point hd hz).mpr ((mul_eq_zero.mp h).resolve_left x)

theorem Frame.bundle (s : Frame) (sub : I ⊆ s.tests)
    (h : ∀ v ∈ I, factor v ^ s.count v ∣ F) :
    (∏ v ∈ I, factor v ^ s.count v) ∣ F := by
  induction I using Finset.induction_on generalizing F with
  | empty => simp
  | @insert v I ne ih =>
    obtain ⟨G,eq⟩ := h v (mem_insert_self ..)
    rw [prod_insert ne,eq]
    refine mul_dvd_mul_left _ (ih (fun w hw => sub (mem_insert_of_mem hw)) ?_)
    intro w hw
    have a := sub (mem_insert_self v I)
    have b := sub (mem_insert_of_mem hw)
    have dv := h w (mem_insert_of_mem hw)
    rw [eq] at dv
    exact cancel_factors (idx_pos b) (idx_pos a) (fun e => ne ((s.unique a b e).symm ▸ hw)) dv

theorem Frame.matching (s : Frame) (first : (X-1)^r ∣ F)
    (h : ∀ v ∈ s.tests, factor v ^ s.count v ∣ F) : s.complete r ∣ F := by
  obtain ⟨G,eq⟩ := first
  rw [Frame.complete,eq]
  refine mul_dvd_mul_left _ (s.bundle (Subset.refl _) ?_)
  intro v hv
  have g : factor v ^ s.count v ∣ phi 1 ^ r * G := by
    rw [show phi 1=X-1 by simp [phi],←eq]; exact h v hv
  exact cancel_factors (idx_pos hv) one_pos (idx_gt (Frame.member.mp hv).1).ne g

theorem Portion.matching (q : Portion s r n D s.flex pay F) (first : s.beginning r ∣ F) :
    s.complete r ∣ q.Z-C q.cost*F := by
  have at1 : (X-1)^r ∣ F := dvd_trans (dvd_mul_right _ (s.mult s.start)) first
  refine s.matching (dvd_sub q.first (dvd_mul_of_dvd_right at1 _)) ?_
  intro v hv
  by_cases f : s.Free v
  · exact q.target v (mem_filter.mpr ⟨hv,f⟩)
  · have h := (Frame.primary hv r).trans first
    rw [Frame.start,if_neg f] at h
    exact dvd_sub (q.others v hv (fun w => f (mem_filter.mp w).2)) (dvd_mul_of_dvd_right h _)

end
end Shortest.Frequency
