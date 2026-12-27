import LocalXII.Blocks
import LocalXII.Mix
import Arithmetic.Grade
import F167.Target

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve

variable {n : ℕ} {mode : Option ℤ} {H J : ℤ[X]} {W U : ℝ[X]}

structure Frame (n : ℕ) (mode : Option ℤ) (H : ℤ[X]) (W : ℝ[X]) : Prop where
  valid : ∀ σ, mode = some σ → Bit σ ∧ Even n
  fitZ : H.natDegree < n
  fitR : W.natDegree < n
  odd : AllOdd n H.coeff
  foldZ : law n H mode
  foldR : law n W mode

theorem Frame.pair (p : Frame n mode H W) : PairSpec n H.coeff W.coeff mode := by
  cases mode with
  | none => exact trivial
  | some σ =>
    obtain ⟨unit,ev⟩ := p.valid σ rfl
    exact ⟨unit,ev,by simpa using (law_iff p.fitZ).mp p.foldZ _ rfl,
      (law_iff p.fitR).mp p.foldR _ rfl⟩

theorem Frame.of_pair (z : H.natDegree < n) (r : W.natDegree < n)
    (odd : AllOdd n H.coeff) (p : PairSpec n H.coeff W.coeff mode) : Frame n mode H W := by
  refine ⟨?_,z,r,odd,(law_iff z).mpr ?_,(law_iff r).mpr ?_⟩
  · intro σ e; subst mode; exact ⟨p.1,p.2.1⟩
  · intro σ e; subst mode; simpa using p.2.2.1
  · intro σ e; subst mode; exact p.2.2.2

theorem Frame.unit (p : Frame n mode H W) (σ : ℤ) (e : mode = some σ) : Bit σ :=
  (p.valid σ e).1

theorem Frame.adjust (p : Frame n mode H W) (short : J.natDegree < n)
    (twice : ∃ T : ℤ[X], J = 2*T) (small : U.natDegree < n) :
    Frame n mode (H+mix n J mode) (W+mix n U mode) := by
  refine ⟨p.valid,(natDegree_add_le _ _).trans_lt (max_lt p.fitZ (mix_deg short mode)),
    (natDegree_add_le _ _).trans_lt (max_lt p.fitR (mix_deg small mode)),?_,
    p.foldZ.plus (mix_fold _ _ p.unit),p.foldR.plus (mix_fold _ _ p.unit)⟩
  obtain ⟨T,rfl⟩ := twice
  intro i hi
  rw [coeff_add,add_sub_right_comm,mix_two,show (2:ℤ[X]) = C 2 by rw [_root_.map_ofNat],
    coeff_C_mul]
  exact dvd_add (p.odd _ hi) (dvd_mul_right _ _)

theorem frame_word {h : ℕ → ℤ} {w : ℕ → ℝ} (pos : 0 < n)
    (odd : AllOdd n h) (p : PairSpec n h w mode) :
    Frame n mode (wordPoly ℤ n h) (wordPoly ℝ n w) := by
  refine Frame.of_pair ((word_degree _ _).trans_lt (by omega))
    ((word_degree _ _).trans_lt (by omega)) (fun i hi => by rw [word_coeff _ hi]; exact odd i hi) ?_
  cases mode with
  | none => trivial
  | some σ =>
    refine ⟨p.1,p.2.1,fun i hi => ?_,fun i hi => ?_⟩
    · rw [word_coeff _ (by omega),word_coeff _ hi,p.2.2.1 i hi]
    · rw [word_coeff _ (by omega),word_coeff _ hi,p.2.2.2 i hi]

end
end LocalXII
