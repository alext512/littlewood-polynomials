import LocalXII.ImageBudget
import LocalXII.WidthFinal

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Inner XII Filter
variable {Q : Query} {F : DetZ} {M : ℝ} {a c : ℕ}

def make (Q : Query) (F : DetZ) (n k : ℕ) (L T : ℤ[X]) (mode : Option ℤ) (p : ℕ) :=
  let G := Direct.compute Q F L L.natDegree
  if hp : G.Monic then
    pack n (batch Q F hp (XII.copies n k) L L.natDegree n (length k) (n-p) n mode T)
  else 0

theorem make_eq (cq : ExactQuery Q) (f : ExactDet F) (h : Mild n k M) (room : paid M n k ≤ n)
    (p : StringAt k L) (test : XII.Common n k H W (1-allowance M n k))
    (bill : bench M n k L mode H c) :
    make Q F n k L (H %ₘ modulus n k) mode (paid M n k) =
      assemble n k L (H %ₘ modulus n k) mode (paid M n k) := by
  have g := Direct.greatest_spec p.signed
  have v := money p.signed g (length_two h.pos) p.small
    (offer_all _ _ _ _) (allowance_pos _ h.npos h.pos)
    (allowance_one h.npos room) (paid_size h)
  have read := batch_eq cq f g.monic v (encoded h.npos room) bill
  have prod : layers (length k) (XII.copies n k) = modulus n k :=
    (covered h.toRange).finite_product.symm
  dsimp only at read
  rw [pack_back test.gradeZ,prod] at read
  dsimp only [make]
  rw [Direct.compute_eq p.signed g cq f,dif_pos g.monic]
  exact congrArg (pack n) read

theorem partD_inner :
    ∃ c e : ℕ, ∃ M : ℝ, Cheb M ∧ ∃ q : ℕ → ℤ[X], (∀ k : ℕ, 0 < k → StringAt k (q k)) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → Even n → InWindow C n k →
        0 < allowance M n k ∧ allowance M n k ≤ 1 ∧
        allowance M n k ≤ (2*(k:ℝ))^degree M * (4 * Real.log n) / n ∧
        ∀ (H : ℤ[X]) (W : ℝ[X]) (r : Bool), XII.Common n k H W (1-allowance M n k) →
        Meets r n k H.coeff →
        let mode := kind k r
        let T := H %ₘ modulus n k
        let R := make refQuery refDet n k (q k) T mode (paid M n k)
        Cost.Bits (Cost.mapBits (length k) n) T ∧ bench M n k (q k) mode H c ∧
        total c n k M ≤ (n+2)^e ∧ XII.Littlewood n R ∧ XII.OrderEq k R ∧
        R %ₘ modulus n k = T ∧ (if r then Mirror n k R.coeff else XII.Neither n R) ∧
        ∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
          make Q F n k (q k) T mode (paid M n k) = R := by
  obtain ⟨c,e,M,ha,q,hq,rule⟩ := constructive
  refine ⟨c,e,M,ha,q,hq,?_⟩
  intro C hc
  filter_upwards [rule C hc,window hc ha] with n a b k hk even win
  obtain ⟨p,s,le,ok⟩ := a k hk even win
  obtain ⟨mild,room,-⟩ := b k hk win
  refine ⟨p,s,le,?_⟩
  intro H W r t h mode T R
  obtain ⟨z,bill,bound,little,order,keep,ref⟩ := ok H W r t h
  have eq : R = assemble n k (q k) T mode (paid M n k) :=
    make_eq refQuery_exact refDet_exact mild room (hq k hk) t bill
  rw [eq]
  exact ⟨z,bill,bound,little,order,keep,ref,fun _ _ cq f => make_eq cq f mild room (hq k hk) t bill⟩

end Reader

end
end LocalXII
