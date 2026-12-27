import LocalXII.Layers
import LocalXII.Smooth
import LocalXII.Increment

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m g : ℕ → ℕ} {D n s k : ℕ} {J H : ℤ[X]} {A : ℝ[X]} {mode : Option ℤ}

structure Jump (s D n : ℕ) (g : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ)
    (J : ℤ[X]) (U : ℝ[X]) : Prop where
  short : J.natDegree < D
  twice : ∃ T : ℤ[X], J = 2*T
  keep : layers D (before g s) ∣ J
  onTop : ∀ c, s = 1 → bad = some c →
    jet 1 (before g s s) (J.map toC) ≠ c
  matchU : (layers D g).map toReal ∣ U-(J.map toReal-A)
  cost : Patch U n (charge (before g s) D n s / 2)

theorem jump_exists (e : Finish m g D s) (size : (layers D g).natDegree ≤ D)
    (long : 100 * D^7 ≤ n) (keep : (layers D (before g s)).map toReal ∣ A)
    (bad : Option ℂ) : ∃ J U, Jump s D n g A bad J U := by
  let b := before g s
  obtain ⟨R,hR,jetcap,top⟩ := round_increment e.mem b A bad
  let J := 2*(layers D b * R)
  have short : J.natDegree < D := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_ofNat,zero_add]
    exact e.lift_rank hR size
  have kj : layers D b ∣ J := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  let M := 2*(fee b D s:ℝ)*s.totient
  have pos : 0 ≤ M := by unfold M; positivity
  have bound (z : ℂ) (hz : IsPrimitiveRoot z s) :
      ‖jet z (b s) ((J.map toReal - A).map rC)‖ ≤ M := by
    rw [Polynomial.map_sub,rC_toReal,jet_sub]
    refine (jetcap z hz).trans ?_
    unfold M
    rw [← mul_assoc]
    exact mul_le_of_le_one_right pos (radius_pos bad).2
  have count := (layer_count D g).trans size
  have sm := smooth_spec e.mem e.added (fun t _ => before_le g s t) count long
    (dvd_sub (Polynomial.map_dvd toReal kj) keep) pos bound
  refine ⟨J,smooth s D n (b s) g (J.map toReal-A),short,⟨layers D b*R,rfl⟩,kj,top,?_,?_⟩
  · rw [e.layer]
    exact sm.1
  · convert sm.2 using 1
    unfold charge M b
    rw [fee_cast]
    ring

end
end LocalXII
