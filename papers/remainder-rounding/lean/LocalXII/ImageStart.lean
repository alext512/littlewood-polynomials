import LocalXII.ImageD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Spec Cost
variable {F : DetZ}

def initial (F : DetZ) (n k : ℕ) (mode : Option ℤ) :=
  entries F 1 (layers_monic (D₀ k) (readB n k)) (layers_monic (D₀ k) (heavy (K k)))
    mode (readB n k) (heavy (K k)) n (D₀ k) 0 0

def guard (k : ℕ) := layers (D₀ k) (heavy (K k))

theorem shield_valid (hk : 0 < k) (long : 100*(D₀ k)^7 ≤ n) :
    Valid (guard k) n (D₀ k) := by
  have hd : 1 ≤ D₀ k := (by decide : 1 ≤ 2).trans (D₀_two hk)
  have size := (long_enough hd long).1
  refine ⟨by omega,by omega,long,(shield_size hk).trans (by omega),?_⟩
  have mon : (guard k).Monic := layers_monic _ _
  rw [reverse,mon.natDegree_map,reflect_map,← reverse]
  exact Polynomial.map_dvd _ (show guard k ∣ (guard k).reverse by
    rw [guard,layers_reverse hd]
    exact dvd_mul_left _ _)

theorem scales_null : Scales 1 0 :=
  fun i => by rw [coeff_zero]; exact whole_zero _

theorem initial_eq (f : ExactDet F) (hk : 0 < k) (long : 100*(D₀ k)^7 ≤ n)
    (sm : LeanBook (D₀ k) (Direct.initialBook n k mode).logs) :
    initial F n k mode = Direct.initialBook n k mode := by
  have v := shield_valid hk long
  have eq := readB_eq v.positive hk
  unfold initial
  simp only [eq]
  exact entries_eq (layers_monic _ _) (layers_monic _ _) v f (by decide : 0 < 1) scales_null sm

def common (k n : ℕ) (x : Data) :=
  totalDiv (D₀ k) n x.logs

theorem for_next (hp : G.Monic) (v : Valid G n D)
    (long : 100*(D₀ k)^7 ≤ n) (p : ZeroPlan n k mode x) (sm : LeanBook (D₀ k) x.logs) :
    0 < common k n x ∧ Scales (common k n x) (toWord G (feedback G n k mode x n)) := by
  have h := (data_scale (layers_monic _ _) v.two scales_null p).total
  rw [one_mul] at h
  refine ⟨(book_divisor sm long).1,to_word ?_⟩
  intro i
  rw [feedback,readList_eq sm long (hp.map toReal) v.reverse le_rfl]
  exact ((h.clip n).rem hp) i.val

end Reader

end
end LocalXII
