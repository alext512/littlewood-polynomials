import LocalXII.GridChoice

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

def changeZ (s D : ℕ) (g : ℕ → ℕ) (U V : ℤ[X]) :=
  2 * (layers D (before g s) * ((V*U)%ₘ cyclotomic s ℤ))

def changeR (s D n : ℕ) (g : ℕ → ℕ) (A : ℝ[X]) (U V : ℤ[X]) :=
  smooth s D n (before g s s) g ((changeZ s D g U V).map toReal - A)

theorem certify_change (e : Finish m g D s) (size : (layers D g).natDegree ≤ D)
    (long : 100 * D^7 ≤ n) (keep : (layers D (before g s)).map toReal ∣ A)
    {V : ℤ[X]} (p : Rounding s D (before g s) A bad U V) :
    let J := changeZ s D g U V
    let Xr := changeR s D n g A U V
    Jump s D n g A bad J Xr := by
  let b := before g s
  let R := (V*U)%ₘ cyclotomic s ℤ
  obtain ⟨hR,jetcap,top⟩ := certify e.mem p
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
  refine ⟨short,⟨layers D b*R,rfl⟩,kj,top,?_,?_⟩
  · rw [e.layer]
    exact sm.1
  · convert sm.2 using 1
    unfold charge M b
    rw [fee_cast]
    ring

end Schedule

end
end LocalXII
