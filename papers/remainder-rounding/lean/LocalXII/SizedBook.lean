import LocalXII.Recorded
import LocalXII.QueriesD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

structure Small (D : ℕ) (e : Entry) : Prop where
  mem : e.s ∈ Icc 1 D
  mass : ∑ t ∈ Icc 1 D, e.g t ≤ D
  index : before e.g e.s e.s ≤ D
  u : e.U.natDegree < e.s.totient
  v : e.V.natDegree < e.s.totient
  arg : e.A.natDegree ≤ D
  tiny : (e.inc D).natDegree < D

def LeanBook (D : ℕ) (l : Book) := l.length ≤ D ∧ ∀ e ∈ l, Small D e

variable {l : Book} {T : ℤ[X]} {E : ℝ[X]} {A₀ : ℝ}

theorem Record.compact (r : Record n D mode m P T E g l)
    (hp : P.Monic) (size : P.natDegree ≤ D) (incl : layers D g ∣ P)
    (tz : T.natDegree ≤ D) (te : E.natDegree ≤ D) :
    LeanBook D l := by
  refine ⟨r.steps.trans ((natDegree_le_of_dvd incl hp.ne_zero).trans size),?_⟩
  induction r with
  | nil _ => simp
  | @next g s l U V e r tick ih =>
    have low := (natDegree_le_of_dvd incl hp.ne_zero).trans size
    have old : layers D (before g s) ∣ P :=
      (show layers D (before g s) ∣ layers D g by rw [e.layer]; exact dvd_mul_right _ _).trans incl
    intro w hw
    rcases List.mem_cons.mp hw with rfl|prior
    · have kk : (storedZ P T n D mode l).natDegree ≤ D :=
        (natDegree_add_le _ _).trans (max_le tz ((natDegree_modByMonic_le _ hp).trans size))
      have bb := natDegree_modByMonic_le (rSum n D mode l) (hp.map toReal)
      rw [hp.natDegree_map] at bb
      have kr : (storedR P E n D mode l).natDegree ≤ D :=
        (natDegree_add_le _ _).trans (max_le te (bb.trans size))
      refine ⟨e.mem,(layer_count D g).trans low,(before_le g s s).trans (layer_bound e.mem low),
        tick.degree,tick.inverse.1,?_,?_⟩
      · exact (natDegree_C_mul_le _ _).trans
          ((natDegree_sub_le _ _).trans (max_le kr (natDegree_map_le.trans kk)))
      · refine natDegree_mul_le.trans_lt ?_
        rw [natDegree_ofNat,zero_add]
        exact e.lift_rank (rem_degree (mem_Icc.mp e.mem).1 _) low
    · exact ih old w prior

theorem Record.budget (r : Record n D mode m P (H%ₘ P) (W%ₘ P.map toReal) g l)
    (hp : P.Monic) (size : P.natDegree ≤ D) (hd : 1 ≤ D)
    (incl : layers D g ∣ P) (long : 100*D^7 ≤ n)
    (p : Offer m g D n A₀) (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W) :
    let T := H+zSum n D mode l
    let V := W+rSum n D mode l
    LeanBook D l ∧ Frame n mode T V ∧ (layers D (shared m g) ∣ T-H) ∧
      Agree (layers D g) T V ∧ Protect m g T mode ∧ Patch (V-W) n (4*(D:ℝ)^9*A₀) := by
  have t := r.correct hp rfl rfl hd size incl long p fr ok
  have small := r.compact hp size incl ((natDegree_modByMonic_le _ hp).trans size)
    (by refine (natDegree_modByMonic_le _ (hp.map toReal)).trans ?_; rwa [hp.natDegree_map])
  refine ⟨small,t.frame,t.keep,t.agree,t.protect,t.cost.weaken ?_⟩
  have hi : ((layers D g).natDegree:ℝ) ≤ D := by
    exact_mod_cast (natDegree_le_of_dvd incl hp.ne_zero).trans size
  have pos := p.one
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 4*(D:ℝ)^8*A₀)).trans_eq (by ring)

end Schedule

end
end LocalXII
