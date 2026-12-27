import LocalXII.Frame
import LocalXII.Protect
import LocalXII.Patch

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m g : ℕ → ℕ} {D n s : ℕ} {a : ℝ} {mode : Option ℤ} {H H' : ℤ[X]} {W W' : ℝ[X]}

def Agree (P : ℤ[X]) (H : ℤ[X]) (W : ℝ[X]) := P.map toReal ∣ W-H.map toReal

structure Staged (m g : ℕ → ℕ) (D n : ℕ) (mode : Option ℤ) (a : ℝ)
    (H : ℤ[X]) (W : ℝ[X]) (H' : ℤ[X]) (W' : ℝ[X]) : Prop where
  frame : Frame n mode H' W'
  keep : layers D (shared m g) ∣ H'-H
  agree : Agree (layers D g) H' W'
  protect : Protect m g H' mode
  cost : Patch (W'-W) n ((layers D g).natDegree * a)

theorem Staged.first (hd : 1 ≤ D) (profile : ∀ t ∈ Icc 1 D, ¬m t < g t)
    (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W)
    (pos : 0 ≤ a) : Staged m g D n mode a H W H W := by
  have eq : layers D (shared m g) = layers D g := by
    apply prod_congr rfl
    intro i hi
    rw [shared,min_eq_right (not_lt.mp (profile i hi))]
  rw [eq] at ok
  have hn := fr.fitZ
  refine ⟨fr,by simp,ok,fun more => False.elim (profile 1 (mem_Icc.mpr ⟨le_rfl,hd⟩) more),?_⟩
  rw [sub_self]
  exact (Patch.zero (by omega)).weaken (by positivity)

theorem Staged.next (e : Finish m g D s) (size : (layers D g).natDegree ≤ D)
    (long : 100*D^7 ≤ n) (price : charge (before g s) D n s ≤ a)
    (prior : Staged m (before g s) D n mode a H W H' W') :
    ∃ T V, Staged m g D n mode a H W T V := by
  let b := before g s
  let Y := C (half mode) * (W'-H'.map toReal)
  have old : (layers D b).map toReal ∣ Y := dvd_mul_of_dvd_right prior.agree _
  obtain ⟨J,U,c⟩ := jump_exists e size long old (forbidden (m 1) H' mode)
  have bounds := mem_Icc.mp e.mem
  have hd := bounds.1.trans bounds.2
  have big := (long_enough hd long).1
  have fit := c.short.trans_le (by omega : D ≤ n)
  have fr := prior.frame
  refine ⟨H'+mix n J mode,W'+mix n U mode,fr.adjust fit c.twice c.cost.degree,?_,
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

end
end LocalXII
