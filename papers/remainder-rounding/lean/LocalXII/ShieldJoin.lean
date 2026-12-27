import LocalXII.Second

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
namespace Spec

variable {n k d D : ℕ} {mode : Option ℤ} {A : ℝ} {H : ℤ[X]} {W : ℝ[X]}

structure FirstStep (n k : ℕ) (mode : Option ℤ) (A : ℝ) (H : ℤ[X]) (W : ℝ[X]) : Prop where
  frame : Frame n mode H W
  exactOrder : Exactly k H
  patch : Patch W n (4*(D₀ k:ℝ)^9*A)
  room : ∀ i < n, |W.coeff i| ≤ 1/4
  shield : Agree (layers (D₀ k) (heavy (K k))) H W

theorem first_stage (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : 100*(D₀ k)^7 ≤ n)
    (prices : Offer (b n k) (heavy (K k)) (D₀ k) n A)
    (gap : 48*(D₀ k:ℝ)^9*A ≤ n) : ∃ H W, FirstStep n k mode A H W := by
  have hd : 1 ≤ D₀ k := (by decide : 1 ≤ 2).trans (D₀_two hk)
  obtain ⟨R,fr,dv⟩ := initial hn hk cond hd sg
  have ok : Agree (layers (D₀ k) (shared (b n k) (heavy (K k)))) R 0 := by
    rw [shield_shared n hk,Agree,zero_sub]
    exact dvd_neg.mpr (Polynomial.map_dvd _ dv)
  obtain ⟨H,W,pair,keep,agree,live,width⟩ :=
    LocalXII.extend hd (shield_size hk) long prices fr ok
  have size := width.slack (δ:=1) hn (by simpa) (by simp)
  have sup : ∀ i < n, |W.coeff i| ≤ 1/4 := by
    intro i hi
    linarith [size i hi]
  rw [shield_shared n hk] at keep
  have y := (layer_one hd (b n k)).trans ((dvd_sub_left dv).mp keep)
  rw [b_one] at y
  have witness : jet 1 k (H.map toC) ≠ 0 := by
    unfold Protect at live
    rw [b_one,heavy,Nat.totient_one,Nat.div_one] at live
    exact live (k_lt hk) sg
  rw [sub_zero] at width
  exact ⟨H,W,pair,⟨y,neq_order witness⟩,width,sup,agree⟩

theorem FirstStep.slack (hk : 0 < k) (le : D₀ k ≤ D) (p : FirstStep n k mode A H W) :
    Slack (layers D (heavy (K k))) n H.coeff W.coeff mode (1/2) := by
  refine ⟨by norm_num,by norm_num,p.frame.odd,?_,?_,p.frame.pair⟩
  · rw [pack_back p.frame.fitZ,pack_back p.frame.fitR,← (covered hk le).finite_product,
      (covered hk le_rfl).finite_product]
    exact p.shield
  · exact fun i hi => (p.room i hi).trans (by norm_num)

end Spec

end
end LocalXII
