import LocalXII.Cuts
import LocalXII.Transport
import LocalXII.Window

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n b a m q : ℕ} {L G : ℤ[X]} {W : ℕ → ℝ} {x y : Vec G} {δ : ℝ}

theorem end_cost (h : Signed L d) (g : GcdOf L d G) (room : 10*d^2 ≤ m)
    (left : GoodCut G n W a x) (right : GoodCut G n W (a+m) y) :
    Box (column G) (Ico a (a+m)) (8*(G.natDegree:ℝ)*d^2/m)
      ((y-x)-seg G a m W) := by
  have t := (spread_border h g room right.close (Or.inr rfl)).add
    (spread_border h g room left.close.neg (Or.inl rfl))
  rw [pref_add,show y - (pref G W a + seg G a m W) + -(x-pref G W a) =
      (y-x)-seg G a m W by abel] at t
  exact t.weaken (by unfold unitCost; exact le_of_eq (by ring))

/-- The local power-basis coordinates recovered from two adjacent global cuts. -/
def localTarget (G : ℤ[X]) (a : ℕ) (x y : Vec G) : Lat G :=
  fun i => ⌊unshift G a (y-x) i⌋

theorem block_fit (h : Signed L d) (g : GcdOf L d G) (p : Params d q δ)
    (win : WindowOK d q m δ) (fit : a+m ≤ n) (few : b ≤ 4)
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4)
    (left : GoodCut G n W a x) (right : GoodCut G n W (a+m) y) :
    let z := localTarget G a x y
    OddOn (column G) m z ∧ slide G a (toR z) = y-x ∧
      Box (column G) (range m) (allowance d m (J d q m) b) (toR z) := by
  intro z
  obtain ⟨u,odd,acted⟩ := odd_segment h g left.odd right.odd
  have read := slide_left h g a ((unshift_view h g a (y-x)).trans acted.symm)
  have zu : z = u := by ext i; simp [z,localTarget,read,toR]
  rw [zu]
  refine ⟨odd,acted, local_box (a:=a) h g ?_⟩
  rw [acted]
  have pre : Box (column G) (Ico a (a+m)) (1-3*δ/4) (seg G a m W) := by
    refine ⟨W,fun i hi => cap i ((mem_Ico.mp hi).2.trans_le fit),?_⟩
    rw [ico_eq]
    rfl
  have sol := pre.add (end_cost h g win.room left right)
  rw [show seg G a m W + ((y - x)-seg G a m W) = y-x by abel] at sol
  exact sol.weaken (win.allow p (g.rank h).2 few)

end
end LocalXII
