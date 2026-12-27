import LocalXII.ImageSecond
import LocalXII.ReadE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Spec Resources
variable {Q : Query} {F : DetZ} {a : ℕ}

def evaluate (Q : Query) (F : DetZ) (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) : ℕ → ℤ :=
  let J := Direct.normal L
  let G := Direct.compute Q F J J.natDegree
  if hp : G.Monic then
    given Q F hp n k (max (D₀ k) L.natDegree) mode J
  else fun _ => 0

def test (Q : Query) (F : DetZ) (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) : Option (ℕ → ℤ) :=
  if lastTwo n ≤ k then none else some (evaluate Q F n k mode L)

theorem rejected (hn : 0 < n) (no : lastTwo n ≤ k) :
    test Q F n k mode L = none ∧
    ∀ z, Obstruction.Signs n z → ¬(X-1:ℤ[X])^k ∣ Obstruction.polynomial n z := by
  refine ⟨if_pos no, fun z sz h => ?_⟩
  rw [lastTwo_eq hn] at no
  exact (not_le_of_gt (necessary hn sz h).1) no

theorem evaluate_eq (cq : ExactQuery Q) (f : ExactDet F) (hk : 0 < k)
    (len : 100*(max (D₀ k) L.natDegree)^7 ≤ n) (p : PairLedger n k mode L a) :
    evaluate Q F n k mode L = Direct.signAt n k mode L := by
  let J := Direct.normal L
  let G := Direct.greatest J J.natDegree
  let D := max (D₀ k) L.natDegree
  have keep : D₀ k ≤ D := le_max_left _ _
  have bound : 1 ≤ D := (by decide : 1 ≤ 2).trans ((D₀_two hk).trans keep)
  have st := p.1
  unfold Direct.hand at st
  dsimp only at st
  have mono : G.Monic := st.divisor.monic
  have v := valid bound (st.degree.trans (le_max_right _ _)) st.normalized st.divisor len
  have same : Direct.compute Q F J J.natDegree = G :=
    Direct.compute_eq st.normalized st.divisor cq f
  change (if hp : (Direct.compute Q F J J.natDegree).Monic then
    given Q F hp n k D mode J else fun _ => 0) = _
  rw [same,dif_pos mono]
  exact given_eq cq f mono v keep hk J st.first p.2.2.1.1.small p.2.2.2.1.1.small

theorem accept (cq : ExactQuery Q) (f : ExactDet F) (hk : 0 < k) (cond : k < Spec.T n)
    (len : 100*(max (D₀ k) L.natDegree)^7 ≤ n) (p : PairLedger n k mode L a) :
    test Q F n k mode L = some (Direct.signAt n k mode L) ∧
    Result n k mode (evaluate Q F n k mode L) := by
  have two := D₀_two hk
  have good : 0 < max (D₀ k) L.natDegree := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hn := (Nat.mul_pos (by decide : 0 < 100) (pow_pos good 7)).trans_le len
  rw [test,lastTwo_eq hn,if_neg (not_le.mpr cond),evaluate_eq cq f hk len p]
  exact ⟨rfl,p.2.1⟩

end Reader

end
end LocalXII
