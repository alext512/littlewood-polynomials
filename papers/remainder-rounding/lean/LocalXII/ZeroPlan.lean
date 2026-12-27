import LocalXII.ApplyD
import LocalXII.TheoremE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open SignReserve Schedule Compression
variable {n k d D q w : ℕ} {mode : Option ℤ} {L G T₀ : ℤ[X]}
  {A δ : ℝ} {x y : Data}

def ZeroPlan (n k : ℕ) (mode : Option ℤ) (x : Data) :=
  Issued (layers (D₀ k) (b n k)) (layers (D₀ k) (heavy (K k)))
    mode (b n k) (heavy (K k)) n (D₀ k) 0 0 x

theorem zero_plan (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) : ∃ x, ZeroPlan n k mode x := by
  have hd : 1 ≤ D₀ k := (by decide : 1 ≤ 2).trans (D₀_two hk)
  obtain ⟨R,fr,dv⟩ := initial hn hk cond hd sg
  have h := issue_exists hn fr (layers_monic _ (b n k)) (layer_rc hd _)
    (layers (D₀ k) (heavy (K k))) (b n k) (heavy (K k)) (D₀ k) 0
  rwa [(modByMonic_eq_zero_iff_dvd (layers_monic _ _)).mpr dv] at h

def leftZ (n k : ℕ) (mode : Option ℤ) (x : Data) := Data.integer n (D₀ k) mode x
def leftR (n k : ℕ) (mode : Option ℤ) (x : Data) := rSum n (D₀ k) mode x.logs

theorem zero_correct (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : 100*(D₀ k)^7 ≤ n)
    (prices : Offer (b n k) (heavy (K k)) (D₀ k) n A)
    (gap₀ : 48*(D₀ k:ℝ)^9*A ≤ n) (issue : ZeroPlan n k mode x) :
    Reduced n (D₀ k) x ∧ FirstStep n k mode A (leftZ n k mode x) (leftR n k mode x) := by
  have hd : 1 ≤ D₀ k := (by decide : 1 ≤ 2).trans (D₀_two hk)
  obtain ⟨R,fr,dv⟩ := initial hn hk cond hd sg
  have ok : Agree (layers (D₀ k) (shared (b n k) (heavy (K k)))) R 0 := by
    rw [shield_shared n hk,Agree,zero_sub]
    exact dvd_neg.mpr (Polynomial.map_dvd _ dv)
  have built := issued_correct (x:=x) hd long (shield_size hk) prices fr ok
    (by rw [shield_shared n hk,(modByMonic_eq_zero_iff_dvd (layers_monic _ _)).mpr dv,
      zero_modByMonic]; exact issue)
  have width := built.budget
  have size := width.slack (δ:=1) hn (by simpa) (by simp)
  have keep := built.keep
  rw [shield_shared n hk] at keep
  have y := (layer_one hd (b n k)).trans ((dvd_sub_left dv).mp keep)
  rw [b_one] at y
  have live := built.protect
  have witness : jet 1 k ((leftZ n k mode x).map toC) ≠ 0 := by
    unfold Protect at live
    rw [b_one,heavy,Nat.totient_one,Nat.div_one] at live
    exact live (k_lt hk) sg
  have e : leftR n k mode x = Data.real n (D₀ k) mode x 0 := (zero_add _).symm
  rw [e]
  rw [sub_zero] at width
  refine ⟨built.toReduced,built.frame,⟨y,neq_order witness⟩,width,?_,built.agree⟩
  intro i hi
  linarith [size i hi]

end Spec

end
end LocalXII
