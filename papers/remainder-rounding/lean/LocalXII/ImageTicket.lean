import LocalXII.ImageTests
import LocalXII.TotalQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost
variable {F : DetZ} {q : ℕ}

def solve (F : DetZ) (P G : ℤ[X]) (a : ℕ) :=
  let Z := mult P G
  pack P.natDegree fun i =>
    if h : i < P.natDegree then
      F _ (Z.updateCol ⟨i,h⟩ (Cost.vec P a)) / F _ Z
    else 0

theorem solve_eq (f : ExactDet F) (P G : ℤ[X]) (a : ℕ) :
    solve F P G a = Direct.solveTicket P G a := by
  unfold solve Direct.solveTicket
  simp only [show ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ),
    F ι A = A.det from fun ι _ _ A => f ι A]

def digitsOf (q : ℕ) (A : ℝ[X]) :=
  pack (A.natDegree+1) (fun i => ⌊(q:ℝ)*A.coeff i⌋)

theorem digitsOf_ok (h : Scales q A) : Direct.scaledBy q (digitsOf q A) A := by
  intro i
  rw [digitsOf,Compression.site]
  split
  next =>
    obtain ⟨z,e⟩ := h i
    rw [← e,Int.floor_intCast]
  next hi => rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]; simp

def emit (F : DetZ) (q D s : ℕ) (mode : Option ℤ) (m g : ℕ → ℕ)
    (H : ℤ[X]) (W : ℝ[X]) : Entry :=
  let U := gap mode H W
  let a := before g s
  ⟨s,g,U,Direct.readTarget s D q (m 1) a (digitsOf q U) H mode,
    solve F (cyclotomic s ℤ) (generator a D s) (fee a D s)⟩

theorem emit_eq (f : ExactDet F) (pos : 0 < q) (hs : 0 < s)
    (h : Scales q (gap mode H W)) (D : ℕ) (m g : ℕ → ℕ) :
    emit F q D s mode m g H W = Direct.step D s mode m g H W := by
  simp only [emit,Direct.read_target pos hs (digitsOf_ok h),solve_eq f,Direct.step,Direct.ticketOf]

theorem stored_gap (hp : G.Monic) (hn : 2 ≤ n) (a : Scales q E)
    (h : Record n D mode m G T E g l) :
    Scales (2*(q*totalDiv D n l)) (gap mode (storedZ G T n D mode l) (storedR G E n D mode l)) :=
  ((a.offset _).add ((cover hp hn a h).total.rem hp)).gap mode _

end Reader

end
end LocalXII
