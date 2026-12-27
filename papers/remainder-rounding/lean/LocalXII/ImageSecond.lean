import LocalXII.ImageStart

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Spec
variable {Q : Query} {F : DetZ}

def reserved (n k D : ℕ) (mode : Option ℤ) (x : Data) :=
  top (layers_monic D (heavy (K k))) (x.early + first (D₀ k) x.logs) n mode

theorem reserved_eq (n k D : ℕ) (mode : Option ℤ) (x : Data) :
    reserved n k D mode x = secondData n k D mode x := by
  rw [reserved,top_eq,secondData]
  rfl

def second (F : DetZ) (hp : G.Monic) (n k D : ℕ) (mode : Option ℤ) (x : Data) :=
  plan F (common k n x) hp (heavy (K k)) n D mode
    (reserved n k D mode x) (lookup hp n (D₀ k) mode x n)

theorem second_eq (f : ExactDet F) (hp : G.Monic) (v : Valid G n D) (keep : D₀ k ≤ D)
    (p : ZeroPlan n k mode x) (sm : LeanBook (D₀ k) x.logs)
    (sy : LeanBook D (Direct.planner G (heavy (K k)) n D mode (secondData n k D mode x)
      (feedback G n k mode x n)).logs) :
    second F hp n k D mode x = Direct.planner G (heavy (K k)) n D mode
      (secondData n k D mode x) (feedback G n k mode x n) := by
  have long := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left keep 7)).trans v.long
  obtain ⟨pos,sc⟩ := for_next hp v long p sm
  rw [second,reserved_eq n k D mode x,lookup_eq hp v.size long sm]
  exact plan_eq f hp v pos sc sy

def given (Q : Query) (F : DetZ) (hp : G.Monic) (n k D : ℕ) (mode : Option ℤ) (J : ℤ[X]) :=
  let x := initial F n k mode
  let y := second F hp n k D mode x
  visit Q F hp J J.natDegree (span J.natDegree 1 2) n D mode y (lookup hp n (D₀ k) mode x)

theorem given_eq (cq : ExactQuery Q) (f : ExactDet F) (hp : G.Monic) (v : Valid G n D)
    (keep : D₀ k ≤ D) (hk : 0 < k) (J : ℤ[X])
    (p : ZeroPlan n k mode (Direct.initialBook n k mode))
    (sm : LeanBook (D₀ k) (Direct.initialBook n k mode).logs)
    (sy : LeanBook D (Direct.finalBook G n k D mode).logs) :
    given Q F hp n k D mode J =
      oneSite J G n k J.natDegree (Direct.width J.natDegree (1/2)) D mode
        (Direct.initialBook n k mode) (Direct.finalBook G n k D mode) := by
  have long := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left keep 7)).trans v.long
  have fb : lookup hp n (D₀ k) mode (Direct.initialBook n k mode) =
      feedback G n k mode (Direct.initialBook n k mode) :=
    funext (lookup_eq hp v.size long sm mode)
  have last : second F hp n k D mode (Direct.initialBook n k mode) = Direct.finalBook G n k D mode :=
    second_eq f hp v keep p sm sy
  simp only [given,initial_eq f hk long sm,last,halfSpan,fb,visit_eq cq f hp v sy]
  rfl

end Reader

end
end LocalXII
