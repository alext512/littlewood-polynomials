import LocalXII.OpenEnd

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {G L : ℤ[X]} {d q w l : ℕ} {σ : ℤ} {δ : ℝ} {H : ℕ → ℤ} {W : ℕ → ℝ}

def leftEnd (L G : ℤ[X]) (d w l : ℕ) (σ : ℤ) (t : Vec G) (P : ℕ → Vec G) :=
  readSpan L G d w l ∅ (fun _ => 1) P (middle G l σ t (P l))

def folded (L G : ℤ[X]) (d w l : ℕ) (σ : ℤ) (t : Vec G) (P : ℕ → Vec G) :=
  doubled l σ (leftEnd L G d w l σ t P)

theorem folded_correct (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (long : 4*w ≤ l+l) (odd : AllOdd (l+l) H)
    (align : pref G W (l+l) = pref G (castZ H) (l+l))
    (cap : ∀ i < l+l, |W i| ≤ 1 - 3*δ/4)
    (unit : Bit σ) (a : Sym (l+l) σ H) (b : Sym (l+l) (σ:ℝ) W) :
    let f := folded L G d w l σ (pref G (castZ H) l) (pref G W)
    Rounded G (l+l) H W f (errorBound G w) ∧ Sym (l+l) σ f := by
  have pos := s.posWidth
  have le : G.natDegree ≤ l := (s.rank h g).trans (by omega)
  have size : G.natDegree ≤ l+l := by omega
  have right := half_total h g size rfl b
  have left := half_total h g size rfl a.cast
  have mid := middle_rule h g le unit (odd_initial G odd (by omega))
    (left.trans (align.symm.trans right.symm))
  let t := pref G (castZ H) l
  let P := pref G W
  let f := leftEnd L G d w l σ t P
  have last : GoodCut G (l+l) W l (middle G l σ t (P l)) := ⟨mid.1,mid.2.1⟩
  have run := span_ok h g s (by omega) (by omega) last (A := ∅) (p := fun _ => 1)
    (by simp) (by simp) cap
  have sm : Sym (l+l) σ (doubled l σ f) := doubled_sym unit _ _
  have small : ∀ i < l+l, |W i| ≤ 1 := fun i hi => (cap i hi).trans (by linarith [s.pos])
  have total : pref G (castZ (doubled l σ f)) (l+l) = pref G W (l+l) := by
    have e : pref G (castZ f) l = middle G l σ t (P l) := last_value (by omega) run
    rw [← half_total h g size rfl sm.cast,first_half _ _ _ le_rfl,e]
    exact mid.2.2.trans right
  have bal := span_balance h g s (by omega) (by omega) last small run
  exact ⟨⟨doubled_bits unit run.signs,(pref_cast_iff h g _ _ _).mp (total.trans align),
    balance_end (tail_balance h g size unit b total bal)⟩,sm⟩

end
end LocalXII
