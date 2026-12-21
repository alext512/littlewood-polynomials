import Arithmetic.ResampledPhase

/-! Selection of a well-separated pair with small conditional error. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

def fiberError (J L : ℕ) (u c : ℕ → ℝ) :=
  projectRow J L (fun k => |u k - c k|)

variable {J L M p : ℕ} {u c e : ℕ → ℝ} {a : ℝ}

theorem error_periodic (hu : Function.Periodic u J) (hc : Function.Periodic c L)
    (hl : L ∣ J) : Function.Periodic (fiberError J L u c) L :=
  project_periodic (distance_periodic hu (repeats hc hl)) L

theorem error_amount (hu : Function.Periodic u J) (hc : Function.Periodic c L)
    (hl : L ∣ J) (hj : 0 < J) :
    mean L (fiberError J L u c) = spread J u c :=
  project_smaller (distance_periodic hu (repeats hc hl)) hj hl

theorem select_pair (hl : 0 < L) (hp : 0 < p) (h : Function.Periodic e L)
    (hn : ∀ i, 0 ≤ e i) (hd : a/4 ≤ pairMean p L M c) (he : mean L e < a/128) :
    ∃ d < p, ∃ r < L, a/8 ≤ separation M c d r ∧
      e r + e (r+d*M) < separation M c d r/8 := by
  by_contra! hfail
  have hb (d : ℕ) (hd' : d < p) :
      mean L (separation M c d) ≤ a/8 + 8*(mean L e + mean L e) := by
    have hu : mean L (separation M c d) ≤
        mean L (fun r => a/8 + 8*(e r + e (r+d*M))) := by
      refine mean_le fun r hr => ?_
      by_cases hg : a/8 ≤ separation M c d r
      · have ha : 0 < a := by
          linarith only [he,mean_nonneg (J:=L) (u:=e) (fun i _ => hn i)]
        linarith only [hfail d hd' r hr hg,ha]
      · linarith only [hg,hn r,hn (r+d*M)]
    rw [mean_add,mean_const hl,mul_mean,mean_add,mean_shift h] at hu
    exact hu
  have hu : pairMean p L M c ≤ a/8 + 8*(mean L e + mean L e) :=
    (mean_le (v := fun _ => a/8 + 8*(mean L e + mean L e)) hb).trans_eq (mean_const hp _)
  linarith only [hu,he,hd]

theorem sixty_three (hu : Function.Periodic u J) (hc : Function.Periodic c L)
    (hl : L ∣ J) (hj : 0 < J) (hp : 0 < p) (hd : a/4 ≤ pairMean p L M c)
    (he : spread J u c < a/128) :
    ∃ d < p, ∃ r < L, a/8 ≤ separation M c d r ∧
      fiberError J L u c r + fiberError J L u c (r+d*M) < separation M c d r/8 := by
  refine select_pair (Nat.pos_of_dvd_of_pos hl hj) hp (error_periodic hu hc hl) ?_ hd
    ((error_amount hu hc hl hj).trans_lt he)
  intro r
  exact mean_nonneg (J:=J) (u:=fun i => |u (r+i*L)-c (r+i*L)|) (fun _ _ => abs_nonneg _)

end
end Arithmetic.ContinuousTime
