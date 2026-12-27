import LocalXII.BlockFit
import SignReserve.Theorem

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

def localFix (A : Finset ℕ) (a m : ℕ) := (range m).filter fun i => a+i ∈ A

theorem localFix_le (A : Finset ℕ) (a m : ℕ) : (localFix A a m).card ≤ A.card := by
  apply card_le_card_of_injOn (fun i => a+i)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ e => Nat.add_left_cancel e

/-- This uses only the signed input, two rounded cuts and the prescribed sites. -/
def piece (L G : ℤ[X]) (d a m : ℕ) (A : Finset ℕ) (p : ℕ → ℤ)
    (x y : Vec G) : ℕ → ℤ :=
  construct refQuery refDet d m (data L d) (localFix A a m) (fun i => p (a+i))
    (pad (localTarget G a x y))

variable {L G : ℤ[X]} {d a m n q : ℕ} {δ : ℝ} {x y : Vec G}
  {W : ℕ → ℝ} {A : Finset ℕ} {p : ℕ → ℤ}

structure SignedBlock (G : ℤ[X]) (a m : ℕ) (A : Finset ℕ) (p : ℕ → ℤ)
    (x y : Vec G) (f : ℕ → ℤ) : Prop where
  ok : ∀ i < m, Bit (f i)
  keep : ∀ i < m, a+i ∈ A → f i = p (a+i)
  value : ∑ i ∈ range m, (f i:ℝ) • vec G (a+i) = y-x

theorem piece_correct (h : Signed L d) (g : GcdOf L d G) (pr : Params d q δ)
    (win : WindowOK d q m δ) (fit : a+m ≤ n)
    (few : A.card ≤ 4) (signs : ∀ i ∈ A, Bit (p i))
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4)
    (left : GoodCut G n W a x) (right : GoodCut G n W (a+m) y) :
    SignedBlock G a m A p x y (piece L G d a m A p x y) := by
  have sm := (localFix_le A a m).trans few
  have bs : localFix A a m ⊆ range m := filter_subset _ _
  obtain ⟨odd,act,box⟩ := block_fit h g pr win fit sm cap left right
  have ss : ∀ i ∈ localFix A a m, Bit (p (a+i)) :=
    fun _ hi => signs _ (mem_filter.mp hi).2
  have out := ((corrector h g pr.prime pr.large pr.upper bs (win.long pr sm)
    refQuery_exact refDet_exact).2 (fun i => p (a+i)) ss _ odd (Or.inr box)).1
  refine ⟨fun i hi => out.1 i (mem_range.mpr hi),
    fun i hi e => out.2.1 i (mem_filter.mpr ⟨mem_range.mpr hi,e⟩),?_⟩
  have z := congrArg (fun u => slide G a (toR u)) out.2.2
  simp only [toR_sum,toR_smul,map_sum,map_smul,act] at z
  have e : ∑ i ∈ range m, ((piece L G d a m A p x y) i:ℝ) • slide G a (vec G i) = y-x := z
  simpa only [slide_vec h g] using e

end
end LocalXII
