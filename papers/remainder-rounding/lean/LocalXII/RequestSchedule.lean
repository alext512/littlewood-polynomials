import LocalXII.RequestTicket
import LocalXII.RequestD
import LocalXII.RequestE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Requests
open SignReserve Schedule Cost Resources
open scoped Matrix
variable {n d s q w b a i D k u v : ℕ} {e : Entry} {l : Book} {F : DetZ}
  {τ : ℕ → ℕ} {mode : Option ℤ} {L G : ℤ[X]} {x : Data}

open Spec Direct
variable {ι : Type} {N t : ι → ℕ}

theorem stage_base (h : Poly N t) : Poly N (fun i => spanBits (t i)) := by
  have p := (h.times h).plus h
  have g : Poly N (fun i => matrixBits (wide (t i))) :=
    (p.times (p.plus p)).peak (((p.plus p).plus ((p.plus (fix 0)).plus p.length)).plus
      (p.table (p.plus p).length))
  exact (p.plus g).plus (p.minor g)

theorem one_budget (a : ℕ) :
    ∃ c : ℕ, ∀ {D : ℕ} {l : Book} {F : DetZ} {τ : ℕ → ℕ},
      ExactDet F → (∀ i, τ i ≤ i^a) → LeanBook D l → extension τ F D l ≤ (D+2)^c := by
  have base : Poly (id : ℕ → ℕ) id := field fun _ => le_rfl
  obtain ⟨c,p⟩ := ((stage_base base).plus (fix 2)).raise (7*a+3)
  exact ⟨c,fun {_ _ _ _} cd cap h => (extension_price cd cap h).trans (p _)⟩

def stages (τ : ℕ → ℕ) (F : DetZ) (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) :=
  let J := Direct.normal L
  let G := greatest J J.natDegree
  let D := max (D₀ k) L.natDegree
  extension τ F (D₀ k) (initialBook n k mode).logs +
    extension τ F D (finalBook G n k D mode).logs

theorem two_budget (a : ℕ) :
    ∃ c : ℕ, ∀ {n k b : ℕ} {L : ℤ[X]} {mode : Option ℤ} {F : DetZ} {τ : ℕ → ℕ},
      Relation L (k+1) → PairLedger n k mode L b → ExactDet F → (∀ i, τ i ≤ i^a) →
      stages τ F n k mode L ≤ (L.natDegree+2)^c := by
  obtain ⟨j,u⟩ := one_budget a
  have base : Poly (id : ℕ → ℕ) id := field fun _ => le_rfl
  obtain ⟨c,p⟩ := ((base.bigD.peak base).plus (fix 2)).raise j
  refine ⟨c+1,?_⟩
  intro n k b L mode F τ h plan cd cap
  have w : k ≤ L.natDegree := (Nat.le_succ k).trans (length_min h)
  have f : D₀ k ≤ D₀ L.natDegree := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ w) _) _)
  have le : max (D₀ k) L.natDegree ≤ max (D₀ L.natDegree) L.natDegree :=
    max_le (f.trans (le_max_left _ _)) (le_max_right _ _)
  apply square_add
  · exact (u cd cap plan.2.2.1.1.small).trans
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (f.trans (le_max_left _ _)) _) _).trans
        (p L.natDegree))
  · exact (u cd cap plan.2.2.2.1.1.small).trans
      ((Nat.pow_le_pow_left (Nat.add_le_add_right le _) _).trans (p L.natDegree))

end Requests

end
end LocalXII
