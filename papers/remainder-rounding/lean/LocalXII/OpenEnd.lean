import LocalXII.Balance
import LocalXII.Double

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {G L : ℤ[X]} {d n q w l : ℕ} {δ : ℝ} {H f : ℕ → ℤ} {W : ℕ → ℝ}

structure Rounded (G : ℤ[X]) (n : ℕ) (H : ℕ → ℤ) (W : ℕ → ℝ) (f : ℕ → ℤ)
    (M : ℝ) : Prop where
  bits : ∀ i < n, Bit (f i)
  intact : G ∣ pack n f - pack n H
  discrepancy : Discrepancy G n W f M

def ends (n : ℕ) : Finset ℕ := {0,1,n-2,n-1}

def endBit (n i : ℕ) : ℤ := if i = n-2 then -1 else 1

def free (L G : ℤ[X]) (d w n : ℕ) (P : ℕ → Vec G) :=
  readSpan L G d w n (ends n) (endBit n) P (P n)

theorem end_exclusion (ge : 4 ≤ n) (pins : ∀ i < n, i ∈ ends n → f i = endBit n i) :
    ¬Sym n 1 f ∧ ¬Sym n (-1) f := by
  have f0 : f 0 = 1 := (pins _ (by omega) (by simp [ends])).trans (if_neg (by omega))
  have f1 : f 1 = 1 := (pins _ (by omega) (by simp [ends])).trans (if_neg (by omega))
  have f2 : f (n-2) = -1 := (pins _ (by omega) (by simp [ends])).trans (if_pos rfl)
  have f3 : f (n-1) = 1 := (pins _ (by omega) (by simp [ends])).trans (if_neg (by omega))
  refine ⟨fun sy => ?_,fun sy => ?_⟩
  · have := sy 1 (by omega)
    rw [show n-1-1 = n-2 by omega,one_mul] at this
    omega
  · have := sy 0 (by omega)
    rw [Nat.sub_zero,neg_one_mul] at this
    omega

theorem free_correct (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (long : 4*w ≤ n) (odd : AllOdd n H) (align : pref G W n = pref G (castZ H) n)
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4) :
    let a := free L G d w n (pref G W)
    Rounded G n H W a (errorBound G w) ∧ (¬Sym n 1 a ∧ ¬Sym n (-1) a) := by
  have pos := s.posWidth
  have ge : 4 ≤ n := by omega
  have few : (ends n).card ≤ 4 := by
    unfold ends
    rw [card_insert_of_not_mem (by simp; omega),card_insert_of_not_mem (by simp; omega),
      card_insert_of_not_mem (by simp; omega),card_singleton]
  have ok : ∀ i ∈ ends n, Bit (endBit n i) := by
    intro i _
    unfold endBit
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have last := last_good ((s.rank h g).trans (by omega)) odd align
  have run := span_ok h g s (by omega) le_rfl last few ok cap
  have small : ∀ i < n, |W i| ≤ 1 := fun i hi => (cap i hi).trans (by linarith [s.pos])
  exact ⟨⟨run.signs,(pref_cast_iff h g _ _ _).mp ((last_value (by omega) run).trans align),
    balance_end (span_balance h g s (by omega) le_rfl last small run)⟩,end_exclusion ge run.pins⟩

end
end LocalXII
