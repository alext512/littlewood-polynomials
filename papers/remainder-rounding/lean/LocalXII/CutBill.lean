import LocalXII.Solver

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Backend
open Schedule
variable {d n b w i a j t q : ℕ} {L G : ℤ[X]} {H : ℕ → ℤ} {W : ℕ → ℝ}
  {δ : ℝ} {mode : Option ℤ} {Q : Query} {F : DetZ} {x y z : Vec G}

theorem paid_cut (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (long : 4*w ≤ n) (odd : AllOdd n H) (align : pref G W n = pref G (castZ H) n)
    (par : PairSpec n H W mode) (i t : ℕ) :
    let a := ask w n i mode t
    GoodCut G n W a (boundary G mode (extent n mode) (pref G (castZ H) (n/2))
      a (pref G W a)) := by
  cases mode with
  | none =>
    dsimp only [extent]
    rw [boundary_end G n _ (pref G W)]
    exact all_cuts h g s (by omega) le_rfl (last_good ((s.rank h g).trans (by omega)) odd align) _
  | some σ =>
    obtain ⟨unit,⟨l,rfl⟩,a,b⟩ := par
    have le : G.natDegree ≤ l := (s.rank h g).trans (by omega)
    have size : G.natDegree ≤ l+l := by omega
    have right := half_total h g size rfl b
    have left := half_total h g size rfl a.cast
    have mid := middle_rule h g le unit (odd_initial G odd (by omega))
      (left.trans (align.symm.trans right.symm))
    have endp : GoodCut G (l+l) W l (middle G l σ (pref G (castZ H) l) (pref G W l)) :=
      ⟨mid.1,mid.2.1⟩
    dsimp only [ask,extent]
    rw [show (l+l)/2 = l by omega,boundary_mid G σ l _ (pref G W)]
    exact all_cuts h g s (by omega) (by omega) endp _

theorem limits (hn : 4 ≤ n) (mode : Option ℤ) :
    (overrideSet n mode).card ≤ 4 ∧
    ∀ i ∈ overrideSet n mode, Bit (overrideBit n mode i) := by
  cases mode with
  | some => simp [overrideSet]
  | none =>
    constructor
    · rw [overrideSet,ends,card_insert_of_not_mem (by simp; omega),
        card_insert_of_not_mem (by simp; omega),card_insert_of_not_mem (by simp; omega),
        card_singleton]
    intro i _
    rw [overrideBit,endBit]
    split <;> simp [Bit]

end Backend

end
end LocalXII
