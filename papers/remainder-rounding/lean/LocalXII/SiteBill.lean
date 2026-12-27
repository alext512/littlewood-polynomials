import LocalXII.CutBill

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Backend
open Schedule
variable {d n b w i a j t q : ℕ} {L G : ℤ[X]} {H : ℕ → ℤ} {W : ℕ → ℝ}
  {δ : ℝ} {mode : Option ℤ} {Q : Query} {F : DetZ} {x y z : Vec G}

def call (Q : Query) (F : DetZ) (L G : ℤ[X]) (d w n i : ℕ)
    (mode : Option ℤ) (t x y : Vec G) : ℤ :=
  let a := ask w n i mode 0
  let b := ask w n i mode 1
  let T := boundary G mode (extent n mode) t
  polarity n i mode * fitted Q F L G d a (b-a) (overrideSet n mode) (overrideBit n mode)
    (T a x) (T b y) (location n i mode-a)

theorem call_eq (cq : ExactQuery Q) (cd : ExactDet F) (z x y : Vec G) :
    call Q F L G d w n i mode z x y = answer L G d w n i mode z x y := by
  simp only [call,answer,identical cq cd]

def Charged (Q : Query) (F : DetZ) (L G : ℤ[X]) (d w n i : ℕ)
    (mode : Option ℤ) (t x y : Vec G) : Prop :=
  let a := ask w n i mode 0
  let b := ask w n i mode 1
  let T := boundary G mode (extent n mode) t
  w ≤ b-a ∧ b-a ≤ 2*w ∧ a ≤ location n i mode ∧ location n i mode < b ∧ b ≤ n ∧
    Bill Q F L G d a (b-a) (overrideSet n mode) (overrideBit n mode) (T a x) (T b y)

theorem charged (cq : ExactQuery Q) (cd : ExactDet F)
    (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (long : 4*w ≤ n) (odd : AllOdd n H) (align : pref G W n = pref G (castZ H) n)
    (par : PairSpec n H W mode) (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4) (good : i < n) :
    Charged Q F L G d w n i mode (pref G (castZ H) (n/2))
      (pref G W (ask w n i mode 0)) (pref G W (ask w n i mode 1)) := by
  have pos := s.posWidth
  have even : ∀ σ, mode = some σ → Even n := by
    rintro σ rfl
    exact par.2.1
  obtain ⟨le,lt,e,l,x,y⟩ := ask_bounds pos long good even
  have d := Nat.add_sub_of_le (le.trans lt.le)
  obtain ⟨few,signs⟩ := limits (by omega : 4 ≤ n) mode
  refine ⟨x,y,le,lt,e.trans l,piece_bill cq cd h g s.toParams (s.all _ x y)
    (d.le.trans (e.trans l)) few signs cap (paid_cut h g s long odd align par i 0) ?_⟩
  rw [d]
  exact paid_cut h g s long odd align par i 1

end Backend

end
end LocalXII
