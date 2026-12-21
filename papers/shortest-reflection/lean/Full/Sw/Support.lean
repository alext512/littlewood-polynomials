import Sw.Total

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k L : ℕ} {s : Frame} {μ : ℕ → ℕ}

theorem Limits.at_test (l : Limits L k s.cap s.U s.P s.Q s.cut μ)
    (hd : d ∈ band L) (live : 0 < μ d) :
    ∃ v ∈ s.tests, idx v = d ∧ μ d ≤ s.count v := by
  obtain ⟨le,p,j,hp,eq,g,f⟩ := l.test d hd live
  have pm : 0 < d := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have inS : tag p j ∈ s.tests := by
    refine Frame.member.mpr ⟨hp,by rw [idx_tag,← eq]; exact le.le,?_⟩
    change p = s.P → j ≤ s.m
    intro w
    have e := (g w).1
    rw [eq,w,Frame.Q] at e
    exact Nat.le_of_succ_le_succ ((Nat.pow_dvd_pow_iff_le_right s.pr.one_lt).mp e)
  refine ⟨tag p j,inS,eq.symm,?_⟩
  rw [Frame.count,idx_tag,← eq]
  by_cases z : p = s.P
  · rw [if_pos (show (tag p j).1=s.P from z)]
    exact (g z).2
  rw [if_neg (show (tag p j).1≠s.P from z)]
  split
  next h =>
    obtain e|⟨a,b⟩ := h
    · exact (z e).elim
    · exact (f z).2 a b
  next _ =>
    have u := (up_le (k:=s.cap) (Nat.totient_pos.mpr pm)).mp le_rfl
    exact Nat.le_of_mul_le_mul_left ((f z).1.trans u) (Nat.totient_pos.mpr pm)

theorem Limits.dvd (l : Limits L k s.cap s.U s.P s.Q s.cut μ) (pL : 0 < L)
    (w : s.U ≤ L) : fieldP (orders L) μ ∣ s.complete k := by
  let I := s.tests.image idx
  have sub : I ⊆ band L := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    obtain ⟨p,h⟩ := mem_band.mp (test_band hv)
    exact mem_band.mpr ⟨p,h.trans w⟩
  have g : fieldP (band L) μ = ∏ v ∈ s.tests, factor v ^ μ (idx v) := by
    unfold fieldP
    rw [← prod_subset sub (fun d hd hn => ?_),prod_image s.unique]
    · rfl
    · have h : μ d = 0 := by
        by_contra! h
        obtain ⟨v,a,b,_⟩ := l.at_test hd (Nat.pos_of_ne_zero h)
        exact hn (mem_image.mpr ⟨v,a,b⟩)
      simp [h]
  have z : 1 ∈ orders L := orders_mem.mpr ⟨by decide,pL⟩
  unfold fieldP
  rw [← mul_prod_erase _ _ z,l.fixed,← band,← fieldP,g,Frame.complete]
  apply mul_dvd_mul
  · simp [phi]
  · unfold Frame.cycle Frame.mult
    refine prod_dvd_prod_of_dvd _ _ fun v hv => pow_dvd_pow _ ?_
    rcases Nat.eq_zero_or_pos (μ (idx v)) with e|e
    · rw [e]; exact Nat.zero_le _
    · obtain ⟨a,ha,eq,h⟩ := l.at_test (sub (mem_image_of_mem idx hv)) e
      rwa [s.unique ha hv eq] at h

end
end Shortest.Frequency
