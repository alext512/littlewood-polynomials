import LocalXII.ChangeD
import LocalXII.Stage

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

def gap (mode : Option ℤ) (H : ℤ[X]) (W : ℝ[X]) :=
  C (half mode) * (W - H.map toReal)

def avoid (s k : ℕ) (H : ℤ[X]) (mode : Option ℤ) : Option ℂ :=
  if s = 1 then forbidden k H mode else none

theorem same_gap {K : ℤ[X]} (z : P ∣ K-H) (r : P.map toReal ∣ B-W) (mode : Option ℤ) :
    P.map toReal ∣ gap mode K B - gap mode H W := by
  have zh := Polynomial.map_dvd toReal z
  rw [Polynomial.map_sub] at zh
  unfold gap
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (by convert dvd_sub r zh using 1; abel) _

theorem same_top {K : ℤ[X]} (e : Finish m g D s) (dv : layers D g ∣ P)
    (z : P ∣ K-H) (eq : s = 1) (mode : Option ℤ) :
    avoid s (m 1) K mode = forbidden (m 1) H mode := by
  subst s
  have pos := (mem_Icc.mp e.mem).2
  have lead := (pow_dvd_pow (X-1:ℤ[X]) (Nat.succ_le_of_lt e.more)).trans
    ((layer_one pos g).trans (dv.trans z))
  have a := Polynomial.map_dvd toC lead
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] at a
  have j := jet_flat 1 (m 1) (K.map toC - H.map toC) (by rwa [map_one])
  rw [jet_sub,sub_eq_zero] at j
  rw [avoid,if_pos rfl,forbidden,forbidden,j]

theorem short_change {K V : ℤ[X]} (e : Finish m g D s)
    (size : (layers D g).natDegree ≤ D) (long : 100*D^7 ≤ n) (dv : layers D g ∣ P)
    (z : P ∣ K-H) (r : P.map toReal ∣ B-W)
    (ok : Agree (layers D (before g s)) H W)
    (p : Rounding s D (before g s) (gap mode K B) (avoid s (m 1) K mode) U V) :
    Jump s D n g (gap mode H W) (forbidden (m 1) H mode)
      (changeZ s D g U V) (changeR s D n g (gap mode K B) U V) := by
  have sub : layers D (before g s) ∣ layers D g := by rw [e.layer]; exact dvd_mul_right _ _
  have near := (Polynomial.map_dvd toReal dv).trans (same_gap z r mode)
  have old : (layers D (before g s)).map toReal ∣ gap mode H W := dvd_mul_of_dvd_right ok _
  have low := (Polynomial.map_dvd toReal sub).trans near
  have check := certify_change e size long ((dvd_sub_left old).mp low) p
  refine ⟨check.short,check.twice,check.keep,?_,?_,check.cost⟩
  · intro c eq h
    exact check.onTop c eq ((same_top e dv z eq mode).trans h)
  · convert dvd_sub check.matchU near using 1
    abel

end Schedule

end
end LocalXII
