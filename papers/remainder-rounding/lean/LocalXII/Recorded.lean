import LocalXII.Book

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

theorem advance {H' : ℤ[X]} {W' : ℝ[X]} {a : ℝ} (e : Finish m g D s) (size : (layers D g).natDegree ≤ D)
    (long : 100*D^7 ≤ n) (price : charge (before g s) D n s ≤ a)
    (prior : Staged m (before g s) D n mode a H W H' W')
    {J : ℤ[X]} {U : ℝ[X]}
    (c : Jump s D n g (gap mode H' W') (forbidden (m 1) H' mode) J U) :
    Staged m g D n mode a H W (H'+mix n J mode) (W'+mix n U mode) := by
  let b := before g s
  have bounds := mem_Icc.mp e.mem
  have hd := bounds.1.trans bounds.2
  have big := (long_enough hd long).1
  have fit := c.short.trans_le (by omega : D ≤ n)
  have fr := prior.frame
  refine ⟨fr.adjust fit c.twice c.cost.degree,?_,
    mixed_match hd fr.fitZ fr.fitR fit c.cost.degree fr.foldZ fr.foldR c.matchU,
    c.protect e size long prior.protect,?_⟩
  · rw [add_sub_right_comm,← e.share]
    have sub : layers D (shared m b) ∣ layers D b :=
      layers_dvd (fun _ _ => min_le_right _ _)
    exact dvd_add prior.keep (sub.trans (mix_member fit (layer_rc hd _) c.keep mode))
  · rw [add_sub_right_comm]
    apply (prior.cost.add (c.cost.mix fr.unit)).weaken
    have nonneg := (charge_nonneg _ _ _ _).trans price
    have len : (layers D b).natDegree + 1 ≤ (layers D g).natDegree := e.shrink
    have bd : ((layers D b).natDegree:ℝ) + 1 ≤ (layers D g).natDegree := by exact_mod_cast len
    unfold b at bd
    linarith only [mul_le_mul_of_nonneg_right bd nonneg,price]

variable {A₀ : ℝ} {l : Book} {T : ℤ[X]} {E : ℝ[X]}

theorem Record.correct (r : Record n D mode m P T E g l)
    (hp : P.Monic) (z : T = H%ₘ P) (y : E = W%ₘ P.map toReal)
    (hd : 1 ≤ D) (size : P.natDegree ≤ D) (incl : layers D g ∣ P) (long : 100*D^7 ≤ n)
    (p : Offer m g D n A₀) (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W) :
    Staged m g D n mode (4*(D:ℝ)^8*A₀) H W (H+zSum n D mode l) (W+rSum n D mode l) := by
  subst T E
  induction r with
  | nil stop =>
    have pos := p.one
    rw [zSum,rSum,add_zero,add_zero]
    exact Staged.first hd stop fr ok (by positivity)
  | @next g s l U V e r tick ih =>
    have low := (natDegree_le_of_dvd incl hp.ne_zero).trans size
    have old : layers D (before g s) ∣ P :=
      (show layers D (before g s) ∣ layers D g by rw [e.layer]; exact dvd_mul_right _ _).trans incl
    have prior := ih old (e.offer p) (by rwa [e.share])
    have zk : P ∣ storedZ P (H%ₘ P) n D mode l - (H+zSum n D mode l) := by
      rw [storedZ_eq hp]
      exact Input.residue hp _
    have rk : P.map toReal ∣ storedR P (W%ₘ P.map toReal) n D mode l - (W+rSum n D mode l) := by
      rw [storedR_eq hp]
      rw [modByMonic_eq_sub_mul_div _ (hp.map toReal),sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    rw [zSum,rSum,← add_assoc,← add_assoc]
    exact advance e low long (e.payment p long (layer_bound e.mem low)) prior
      (short_change e low long incl zk rk prior.agree tick)

end Schedule

end
end LocalXII
