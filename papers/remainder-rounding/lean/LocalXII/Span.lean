import LocalXII.Stitch

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Part D (11) applies to every block allowed by the partition. -/
structure Sizes (d q w : ℕ) (δ : ℝ) : Prop extends Params d q δ where
  low : 10*d^2 ≤ w
  all : ∀ m, w ≤ m → m ≤ 2*w → WindowOK d q m δ

variable {L G : ℤ[X]} {d n w l q : ℕ} {δ : ℝ} {A : Finset ℕ}
    {W : ℕ → ℝ} {p : ℕ → ℤ} {T : ℕ → Vec G} {y : Vec G}

theorem Sizes.posWidth (s : Sizes d q w δ) : 0 < w :=
  lt_of_lt_of_le (by have := s.dpos; positivity) s.low

theorem Sizes.rank (s : Sizes d q w δ) (h : Signed L d) (g : GcdOf L d G) :
    G.natDegree ≤ w :=
  (g.rank h).2.trans (by have := s.low; nlinarith)

def cutData (G : ℤ[X]) (l : ℕ) (P : ℕ → Vec G) (y : Vec G) (b : ℕ) :=
  if b = 0 then 0 else if b = l then y else ordinaryCut G b (P b)

def unitBlock (L G : ℤ[X]) (d w l : ℕ) (A : Finset ℕ) (p : ℕ → ℤ)
    (T : ℕ → Vec G) (t : ℕ) :=
  piece L G d (cut w l t) (len w l t) A p (T (cut w l t)) (T (cut w l (t+1)))

def readSpan (L G : ℤ[X]) (d w l : ℕ) (A : Finset ℕ) (p : ℕ → ℤ)
    (P : ℕ → Vec G) (y : Vec G) :=
  stitch w l (unitBlock L G d w l A p (cutData G l P y))

theorem all_cuts (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (fit : w ≤ l) (ln : l ≤ n) (last : GoodCut G n W l y) (t : ℕ) :
    GoodCut G n W (cut w l t) (cutData G l (pref G W) y (cut w l t)) := by
  unfold cutData
  split
  next hz =>
    rw [hz]
    exact first_good _ (((s.rank h g).trans fit).trans ln) _
  next ne =>
    split
    next he => rwa [he]
    have nz : t ≠ 0 := by
      intro et
      exact ne ((congrArg (cut w l) et).trans (cut_zero w l s.posWidth fit))
    exact ordinary_good h g ((s.rank h g).trans (cut_big fit nz)) ((cut_le w l t).trans ln) _

theorem span_ok (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (fit : w ≤ l) (ln : l ≤ n) (last : GoodCut G n W l y)
    (few : A.card ≤ 4) (signs : ∀ i ∈ A, Bit (p i))
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4) :
    SpanOK G w l (cutData G l (pref G W) y) A p
       (readSpan L G d w l A p (pref G W) y) := by
  apply stitch_ok s.posWidth fit (by simp [cutData])
  intro t ht
  obtain ⟨step,lo,hi⟩ := cut_step s.posWidth ht
  have right := all_cuts h g s fit ln last (t+1)
  unfold unitBlock
  rw [← step] at right ⊢
  exact piece_correct h g s.toParams (s.all _ lo hi)
    (step.le.trans ((cut_le _ _ _).trans ln)) few signs cap
    (all_cuts h g s fit ln last t) right

theorem last_value {P : ℕ → Vec G} {f : ℕ → ℤ} (pos : 0 < l)
    (r : SpanOK G w l (cutData G l P y) A p f) :
    pref G (castZ f) l = y := by
  simpa only [cut_end,cutData,if_neg pos.ne',if_pos rfl] using r.joins _ le_rfl

end
end LocalXII
