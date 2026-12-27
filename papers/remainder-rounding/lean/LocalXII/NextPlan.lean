import LocalXII.FirstPlan

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Spec
variable {k w : ℕ} {x y : Data} {J : ℤ[X]}
def interim (D n k : ℕ) := initialBits n k + 3 + mapBits D n
def laterBits (D n k : ℕ) := recordBits (interim D n k + mapBits D n) D n

theorem feedback_cost (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (low : Reduced n (D₀ k) x) (long : 100*(D₀ k)^7 ≤ n)
    (cost : Stored (initialBits n k) (D₀ k) n mode x) (cut : b ≤ n) :
    ∀ i, |feedback G n k mode x b i| ≤ 2^interim D n k := by
  rw [feedback,readList_eq low.small long (c.monic.map toReal) (reverse_closed h c) cut]
  have z := (signed_circles h c dd (fun _ => 0)).1
  have sm : (Compression.clip b (rSum n (D₀ k) mode x.logs)).natDegree ≤ n :=
    (word_degree b _).trans ((Nat.sub_le _ _).trans cut)
  have bd := ((cost.entries.r.clip b).rem z sm).mono
    (by unfold interim; omega : initialBits n k + mapBits D n ≤ interim D n k)
  exact fun i => bd i

theorem second_bound (hk : 0 < k) (le : D₀ k ≤ D) (long : 100*D^7 ≤ n)
    (val : ∀ σ, mode = some σ → Bit σ) (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (low : Reduced n (D₀ k) x) (high : Reduced n D y)
    (cost : Stored (initialBits n k) (D₀ k) n mode x)
    (s : NextPlan G n k D mode x y) :
    Stored (laterBits D n k) D n mode y := by
  have sm := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left le 7)).trans long
  have hd := (by decide : 1 ≤ 2).trans (D₀_two hk)
  have gap : D₀ k < n := by have := (long_enough hd sm).1; omega
  have fit := (left_degree low val).le
  have z : Bits (interim D n k) (secondData n k D mode x) :=
    (cost.integer val gap low).rem (shield_grows hk le) fit
  exact plan_cost h c dd val long (natDegree_modByMonic_le_left.trans fit) z
    (feedback_cost h c dd low sm cost le_rfl) high s

end Cost

end
end LocalXII
