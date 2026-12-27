import LocalXII.Partition
import LocalXII.Piece

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Indices t enumerate blocks. The last condition prescribes the exact
rounded prefix at each join, including the terminal cut. -/
structure SpanOK (G : ℤ[X]) (w l : ℕ) (T : ℕ → Vec G)
    (A : Finset ℕ) (p f : ℕ → ℤ) : Prop where
  signs : ∀ i < l, Bit (f i)
  pins : ∀ i < l, i ∈ A → f i = p i
  joins : ∀ t ≤ l/w, pref G (castZ f) (cut w l t) = T (cut w l t)

def stitch (w l : ℕ) (F : ℕ → ℕ → ℤ) (i : ℕ) :=
  let t := which w l i
  F t (i - cut w l t)

variable {G : ℤ[X]} {w l : ℕ} {T : ℕ → Vec G} {A : Finset ℕ}
    {p : ℕ → ℤ} {F : ℕ → ℕ → ℤ}

theorem stitch_read (pos : 0 < w) (F : ℕ → ℕ → ℤ) {t : ℕ} (ht : t < l/w)
    {i : ℕ} (hi : i < len w l t) :
    stitch w l F (cut w l t + i) = F t i := by
  have := (cut_step pos ht).1
  unfold stitch
  dsimp only
  rw [which_eq pos ht (by omega) (by omega),Nat.add_sub_cancel_left]

theorem stitch_ok (pos : 0 < w) (fit : w ≤ l) (start : T 0 = 0)
    (good : ∀ t < l/w, SignedBlock G (cut w l t) (len w l t) A p
       (T (cut w l t)) (T (cut w l (t+1))) (F t)) :
    SpanOK G w l T A p (stitch w l F) := by
  constructor
  · intro i hi
    obtain ⟨lt,lo,up⟩ := which_ok pos fit hi
    exact (good _ lt).ok _ (by unfold len; omega)
  · intro i hi pres
    obtain ⟨lt,lo,up⟩ := which_ok pos fit hi
    have eq := (good _ lt).keep (i-cut w l (which w l i)) (by unfold len; omega)
    rw [Nat.add_sub_of_le lo] at eq
    exact eq pres
  intro t ht
  induction t with
  | zero => rw [cut_zero _ _ pos fit,start]; simp [pref]
  | succ t ih =>
    have lt : t < l/w := ht
    let a := cut w l t
    let m := len w l t
    have step := (cut_step pos lt).1
    have e : seg G a m (castZ (stitch w l F)) =
        T (cut w l (t+1)) - T (cut w l t) := by
      refine Eq.trans ?_ (good _ lt).value
      unfold seg castZ
      exact sum_congr rfl fun i hi => by rw [stitch_read pos F lt (mem_range.mp hi)]
    rw [← step,pref_add,ih lt.le,e,step]
    abel

end
end LocalXII
