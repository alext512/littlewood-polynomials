import LocalXII.MatrixPort

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {a i w : ℕ} {σ : ℤ} {t r f z : Vec G}
/-- No inverse query is necessary. Use two ordinary reflected tables. -/
theorem inverse_formula (h : Signed L d) (c : GcdOf L d G) (a : ℕ) (f : Vec G) :
    unshift G a f = mirror G G.natDegree (mirror G (a+G.natDegree) f) := by
  let x := unshift G a f
  have eq : mirror G (a+G.natDegree) (slide G a x) = mirror G G.natDegree x := by
    conv_lhs => rw [← vec_start c x]
    rw [map_sum,map_sum]
    change _ = ∑ i : Fin G.natDegree, x i • LocalXII.vec G (G.natDegree-1-i.val)
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [map_smul,map_smul,slide_vec h c,mirror_vec h c (by omega) (by omega)]
    rw [show a+G.natDegree-1-(a+i.val) = G.natDegree-1-i.val by omega]
  rw [show slide G a x = f from unshift_view h c a f] at eq
  rw [eq,mirror_invol h c le_rfl]

theorem Port.mirror (p : Port b f) (c : Circle D G) (rank : D ≤ n) (le : a ≤ n) :
    Port (b+mapBits D n) (LocalXII.mirror G a f) :=
  p.action c rank _ (fun _ _ => by omega)

theorem Port.shift (p : Port b f) (c : Circle D G) (rank : D ≤ n) (le : a ≤ n) :
    Port (b+mapBits D (2*n)) (slide G a f) :=
  p.action c (by omega) _ (fun i hi => by have := c.size; omega)

theorem Port.back (p : Port b f) (h : Signed L d) (c : GcdOf L d G)
    (dd : d ≤ D) (rank : D ≤ n) (le : a ≤ n) :
    Port (b+mapBits D (2*n)+mapBits D (2*n)) (unshift G a f) := by
  have z := (signed_circles h c dd (fun _ => 0)).1
  have u := z.size
  rw [inverse_formula h c]
  exact (p.mirror z (by omega : D ≤ 2*n) (by omega : a+G.natDegree ≤ 2*n)).mirror
    z (by omega) (by omega)

theorem Port.snap (p : Port b f) (h : Signed L d) (c : GcdOf L d G)
    (dd : d ≤ D) (rank : D ≤ n) (le : a ≤ n) :
    Port (b+3*mapBits D (2*n)+1) (toR (snapped G a f)) := by
  have z := (signed_circles h c dd (fun _ => 0)).1
  have low := (Nat.sub_le a G.natDegree).trans le
  have step := ((p.back h c dd rank low).floor (1/2) (by norm_num)
    (by norm_num)).shift z rank low
  rw [slide,action_cast] at step
  exact step.mono (by omega)

end Cost

end
end LocalXII
