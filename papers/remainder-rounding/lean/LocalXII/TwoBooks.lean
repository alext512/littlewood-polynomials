import LocalXII.TotalQ
import LocalXII.Program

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
theorem Covers.read (h : Signed L d) (c : GcdOf L d G) {l : Book}
    (small : LeanBook D l) (long : 100*D^7 ≤ n) (le : b ≤ n) (cost : Covers q D n mode l) :
    Scales q (readList (G.map toReal) n D b mode l) := by
  rw [readList_eq small long (c.monic.map toReal) (reverse_closed h c) le]
  exact (cost.total.clip b).rem c.monic

theorem two_runs (hk : 0 < k) (s : Setup n k mode L J G u w x y)
    (low : Reduced n (D₀ k) x) (high : Reduced n (max (D₀ k) L.natDegree) y)
    (size : 100*(max (D₀ k) L.natDegree)^7 ≤ n) :
    let D := max (D₀ k) L.natDegree
    let a := totalDiv (D₀ k) n x.logs
    let b := totalDiv D n y.logs
    0 < a ∧ 0 < b ∧ a*b ≤ 2^(shiftBits (D₀ k) n + shiftBits D n) ∧
    Covers a (D₀ k) n mode x.logs ∧ Covers (a*b) D n mode y.logs ∧
    ∀ j ≤ n, ∀ i, Whole (a*b) (update G mode y n D j (feedback G n k mode x j) i) := by
  let D := max (D₀ k) L.natDegree
  have sm := (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (le_max_left (D₀ k) L.natDegree) 7)).trans size
  have pos := D₀_two hk
  have thick : 2 ≤ n := by have := (long_enough (by omega) sm).1; omega
  have z : Scales 1 0 := by intro i; rw [coeff_zero]; exact whole_zero _
  have f := data_scale (layers_monic _ _) thick z s.first
  rw [one_mul] at f
  have aux (j : ℕ) (hj : j ≤ n) (i : Fin G.natDegree) :
      Whole (totalDiv (D₀ k) n x.logs) (feedback G n k mode x j i) :=
    f.read s.normalized s.divisor low.small sm hj i
  obtain ⟨p,h⟩ := book_divisor low.small sm
  obtain ⟨r,h',v⟩ := local_denominator s.divisor.monic (by unfold D; omega : 1 ≤ D)
    size (aux n le_rfl) s.second high
  refine ⟨p,r,?_,f,v,?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul h h'
  intro j hj i
  exact ((aux j hj i).offset _).add (v.read s.normalized s.divisor high.small size hj i)

end Cost

end
end LocalXII
