import LocalXII.FeeQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {U V J : ℤ[X]} {bad : Option ℂ} {e : Entry} {l : Book}
def noise (D : ℕ) := 1 + D*(D+D) + D
def hiss (D : ℕ) := D+(noise D+D)

theorem one_totient (hs : s ∈ Icc 1 D) : (s.totient:ℝ) ≤ (2:ℝ)^D := by
  exact_mod_cast ((Nat.totient_le s).trans
    ((mem_Icc.mp hs).2.trans (Nat.lt_two_pow_self : D < 2^D).le))

theorem err_jet (hs : s ∈ Icc 1 D) (cnt : ∑ t ∈ Icc 1 D, g t ≤ D)
    (p : Rounding s D (before g s) A bad U V) (z : ℂ) (hz : IsPrimitiveRoot z s) :
    ‖jet z (before g s s) (((changeZ s D g U V).map toReal - A).map rC)‖ ≤ 2^noise D := by
  rw [Polynomial.map_sub,rC_toReal,jet_sub]
  apply ((certify hs p).2.1 z hz).trans
  have sm : ∑ t ∈ Icc 1 D, before g s t ≤ D :=
    (sum_le_sum (fun t _ => before_le g s t)).trans cnt
  have h : (fee (before g s) D s:ℝ) ≤ 2^(D*(D+D)) := by exact_mod_cast fee_count hs sm
  rw [noise,pow_add,pow_add,pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    ((mul_le_of_le_one_right (by positivity) (radius_pos bad).2).trans (one_totient hs))
    (mul_nonneg (by positivity) (radius_pos bad).1.le) (by positivity)

theorem sound_height (hs : s ∈ Icc 1 D) (cnt : ∑ t ∈ Icc 1 D, g t ≤ D)
    (p : Rounding s D (before g s) A bad U V) (hn : 2 ≤ n) :
    Height (hiss D) (changeR s D n g A U V) := by
  let j := before g s s
  have hj : j ≤ D :=
    (before_le _ _ _).trans ((single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) hs).trans cnt)
  have size := signal_control hs (show 0 < n/2 by omega) cnt (by positivity : 0 ≤ (2:ℝ)^noise D)
    (err_jet hs cnt p) (stride n j)
  have ps : 1 ≤ (stride n j:ℝ) := by exact_mod_cast stride_pos (by omega : 0 < n) j
  intro i
  apply (size.2.project i).trans
  apply (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n/2 by omega))).trans
  rw [hiss,pow_add,pow_add (2:ℝ) (noise D)]
  exact mul_le_mul (one_totient hs) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) ps) _).trans (cheaper hj))
    (by positivity)) (by positivity) (by positivity)

end Cost

end
end LocalXII
