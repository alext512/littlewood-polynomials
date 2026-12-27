import LocalXII.Row

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

def radius (G : ℤ[X]) (w : ℕ) := 2*(G.natDegree:ℝ) + 4*(w:ℝ)
def errorBound (G : ℤ[X]) (w : ℕ) := 4*(G.natDegree:ℝ) + 8*(w:ℝ)

variable {G L : ℤ[X]} {n w l d q : ℕ} {δ : ℝ} {y : Vec G}
    {f p : ℕ → ℤ} {W : ℕ → ℝ} {S : Finset ℕ}

theorem near_join (pos : 0 < w) (fit : w ≤ l) (i : ℕ) (hi : i ≤ l) :
    ∃ t ≤ l/w, cut w l t ≤ i ∧ i - cut w l t ≤ 2*w := by
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨_,le_rfl,by simp [cut_end],by simp [cut_end]⟩
  obtain ⟨lt,low,high⟩ := which_ok pos fit lt
  have := (cut_step pos lt).2.2
  unfold len at this
  exact ⟨_,lt.le,low,by omega⟩

theorem span_balance (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (fit : w ≤ l) (ln : l ≤ n) (last : GoodCut G n W l y)
    (small : ∀ i < n, |W i| ≤ 1) (run : SpanOK G w l (cutData G l (pref G W) y) S p f) :
    Balance G n l W f (radius G w) := by
  intro u cap i hi
  obtain ⟨t,ht,lo,width⟩ := near_join s.posWidth fit i hi
  let a := cut w l t
  have r : |u (pref G (castZ f-W) a)| ≤ 2*(G.natDegree:ℝ) := by
    unfold a
    rw [pref_sub,run.joins t ht]
    exact (all_cuts h g s fit ln last t).close.row cap
  have e := seg_bound cap run.signs small ln a (i-a) ((Nat.add_sub_of_le lo).le.trans hi)
  have size : ((i-a:ℕ):ℝ) ≤ 2*w := by exact_mod_cast width
  unfold radius
  rw [← Nat.add_sub_of_le lo,pref_add,map_add]
  exact (abs_add_le _ _).trans (add_le_add r (e.trans (by linarith)))

theorem balance_end (ok : Balance G n n W f (radius G w)) :
    Discrepancy G n W f (errorBound G w) := by
  rw [show errorBound G w = radius G w+radius G w by unfold errorBound radius; ring]
  exact ok.intervals

end
end LocalXII
