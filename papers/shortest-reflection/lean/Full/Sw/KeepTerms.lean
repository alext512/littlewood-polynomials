import Sw.PlainCaps

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 62000
variable {d n i k r q G L p j : ℕ} {μ : ℕ → ℕ} {u c : Seq ℝ} {g : Seq ℤ}

variable {s : Frame}

def kept (s : Frame) (k : ℕ) :=
  (X-1)^k * s.mult (fun v => min (s.count v) (k/(1000*(idx v).totient)))

theorem kept_dvd (s : Frame) (k : ℕ) : kept s k ∣ s.complete k := by
  apply mul_dvd_mul_left
  exact prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (min_le_left _ _)

theorem Limits.retain (l : Limits L k s.cap s.U s.P s.Q s.cut μ) (pL : 0 < L)
    (w : s.U ≤ L)
    (trimmed_all : ∀ d ∈ band L, μ d ≤ k/(1000*d.totient)) :
    fieldP (orders L) μ ∣ kept s k := by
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
  rw [← mul_prod_erase _ _ z,l.fixed,← band,← fieldP,g,kept]
  apply mul_dvd_mul
  · simp [phi]
  · unfold Frame.mult
    refine prod_dvd_prod_of_dvd _ _ fun v hv => pow_dvd_pow _ (le_min ?_
      (trimmed_all _ (sub (mem_image_of_mem idx hv))))
    rcases Nat.eq_zero_or_pos (μ (idx v)) with e|e
    · rw [e]; exact Nat.zero_le _
    · obtain ⟨a,ha,eq,h⟩ := l.at_test (sub (mem_image_of_mem idx hv)) e
      rwa [s.unique ha hv eq] at h

theorem trim_uses (lo : 0 < k) (hi : k ≤ 168781724) (nd : 61181 ≤ lg n)
    (r : Restriction (2^88) k 1 n 30400 μ) :
    fieldP (orders (2^88)) μ ∣ kept frame3 k :=
  Limits.retain (s:=frame3) (plain_limits lo hi nd r) (by decide) (by decide) (fun _ => trimmed lo hi nd r)

end
end Shortest.Frequency
