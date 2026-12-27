import LocalXII.PlanQ
import LocalXII.TwoBooks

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
def initialBits (n k : ℕ) := recordBits 0 (D₀ k) n

theorem zero_bound (hk : 0 < k) (long : 100*(D₀ k)^7 ≤ n)
    (val : ∀ σ, mode = some σ → Bit σ) (low : Reduced n (D₀ k) x)
    (r : ZeroPlan n k mode x) :
    Stored (initialBits n k) (D₀ k) n mode x := by
  have small := shield_size hk
  have short : (layers (D₀ k) (Spec.b n k)).natDegree ≤ D₀ k := by
    have d := (common_layers (D₀ k) (Spec.b n k) (heavy (K k))).output
    rw [shield_shared n hk] at d
    exact (natDegree_le_of_dvd d (layers_monic _ _).ne_zero).trans small
  have hd := (by decide : 1 ≤ 2).trans (D₀_two hk)
  exact starter (products _ short) (products _ small) hd val long small
    (by rw [natDegree_zero]; exact Nat.zero_le _) (by rw [Bits,Polynomial.map_zero]; exact hzero 0)
    (hzero 0) low r

theorem left_degree (low : Reduced n (D₀ k) x)
    (val : ∀ σ, mode = some σ → Bit σ) :
    (leftZ n k mode x).natDegree < n := by
  have v := low.fits
  have hn : 0 < n := by omega
  exact (natDegree_add_le _ _).trans_lt
    (max_lt (blank_size hn val).1 (mix_deg (v.trans_le (Nat.div_le_self _ _)) mode))

theorem shield_grows (hk : 0 < k) (le : D₀ k ≤ D) :
    Circle D (layers D (heavy (K k))) := by
  have eq := (covered hk le).finite_product.symm.trans ((covered hk le_rfl).finite_product)
  exact products _ (by rw [eq]; exact (shield_size hk).trans le)

theorem Height.clip (h : Height b W) (u : ℕ) :
    Height b (Compression.clip u W) := by
  intro i
  rw [Compression.clip,Compression.site]
  split
  · exact h _
  · rw [abs_zero]; positivity

end Cost

end
end LocalXII
