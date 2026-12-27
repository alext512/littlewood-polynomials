import SignReserve.Backend
import LocalXII.ApplyD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Backend
open Schedule
variable {d n b w i a j t q : ℕ} {L G : ℤ[X]} {H : ℕ → ℤ} {W : ℕ → ℝ}
  {δ : ℝ} {mode : Option ℤ} {Q : Query} {F : DetZ} {x y z : Vec G}

def fitted (Q : Query) (F : DetZ) (L G : ℤ[X]) (d a m : ℕ)
    (A : Finset ℕ) (p : ℕ → ℤ) (x y : Vec G) :=
  construct Q F d m (data L d) (localFix A a m) (fun i => p (a+i))
    (pad (localTarget G a x y))

def Bill (Q : Query) (F : DetZ) (L G : ℤ[X]) (d a m : ℕ)
    (A : Finset ℕ) (p : ℕ → ℤ) (x y : Vec G) : Prop :=
  let B := localFix A a m
  let f := fun i => p (a+i)
  let T := localTarget G a x y
  ∃ size : G.natDegree ≤ m,
    lpCount L G d m size Q F B f T ≤ lpLimit d m ∧
    QuestionBounds L G d (firstPrime d) m size Q F B f T ∧
    (∀ e ≤ d, Budget Q ∅ (design L.coeff d e) (unitAt (SignReserve.W d) e)
      (checkKeys d e) (designWidth d) (SignReserve.W d) 0)

theorem identical (cq : ExactQuery Q) (cd : ExactDet F)
    (A : Finset ℕ) (p : ℕ → ℤ) (x y : Vec G) :
    fitted Q F L G d a b A p x y = piece L G d a b A p x y := by
  rw [unique_query.unique cq refQuery_exact,unique_det.unique cd refDet_exact]
  rfl

theorem piece_bill (cq : ExactQuery Q) (cd : ExactDet F)
    (h : Signed L d) (g : GcdOf L d G) (pr : Params d q δ)
    (win : WindowOK d q b δ) (fit : a+b ≤ n)
    {A : Finset ℕ} {p : ℕ → ℤ} (few : A.card ≤ 4) (signs : ∀ i ∈ A, Bit (p i))
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4)
    (left : GoodCut G n W a x) (right : GoodCut G n W (a+b) y) :
    Bill Q F L G d a b A p x y := by
  have sm := (localFix_le A a b).trans few
  have bs : localFix A a b ⊆ range b := filter_subset _ _
  obtain ⟨odd,_,box⟩ := block_fit h g pr win fit sm cap left right
  have ss : ∀ i ∈ localFix A a b, Bit (p (a+i)) :=
    fun _ hi => signs _ (mem_filter.mp hi).2
  exact (full_schedule h g pr.prime pr.large pr.upper bs (win.long pr sm)
    cq cd ss odd (Or.inr box)).2

end Backend

end
end LocalXII
