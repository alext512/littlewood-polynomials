import LocalXII.Signal
import LocalXII.Length

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {s n D : ℕ} {b g : ℕ → ℕ} {B : ℝ} {Q : ℝ[X]}

structure Patch (Q : ℝ[X]) (n : ℕ) (B : ℝ) : Prop where
  degree : Q.natDegree < n
  mass : ∑ i ∈ range n, |Q.coeff i| ≤ B
  point : ∀ i < n, |Q.coeff i| ≤ 3*B/n

theorem Patch.weaken {T : ℝ} (p : Patch Q n B) (le : B ≤ T) : Patch Q n T :=
  ⟨p.degree,p.mass.trans le,fun i hi => (p.point i hi).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

theorem Patch.zero (pos : 0 < n) : Patch 0 n 0 := by
  refine ⟨by simpa using pos,?_,?_⟩ <;> simp

theorem Patch.add {U : ℝ[X]} {T : ℝ} (p : Patch Q n B) (q : Patch U n T) :
    Patch (Q+U) n (B+T) := by
  refine ⟨(natDegree_add_le _ _).trans_lt (max_lt p.degree q.degree),?_,?_⟩
  · simp only [coeff_add]
    refine (sum_le_sum (s := range n) fun i _ => abs_add_le (Q.coeff i) (U.coeff i)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add p.mass q.mass
  · intro i hi
    rw [coeff_add,mul_add,add_div]
    exact (abs_add_le _ _).trans (add_le_add (p.point i hi) (q.point i hi))

def smooth (s D n j : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) :=
  project (signal s D j (stride n j) (n/2) g (Q.map rC))

theorem smooth_spec (hs : s ∈ Icc 1 D) (here : g s = b s + 1)
    (le : ∀ t ∈ Icc 1 D, b t ≤ g t) (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (long : 100*D^7 ≤ n) (keep : (layers D b).map toReal ∣ Q)
    (pos : 0 ≤ B) (size : ∀ z, IsPrimitiveRoot z s → ‖jet z (b s) (Q.map rC)‖ ≤ B) :
    let U := smooth s D n (b s) g Q
    (layers D b * cyclotomic s ℤ).map toReal ∣ U-Q ∧
      Patch U n (s.totient * (B * rate n (b s))) := by
  have one := mem_Icc.mp hs
  have hd := one.1.trans one.2
  have nn := (long_enough hd long).1
  have hn : 2 ≤ n := by omega
  have r : 0 < n/2 := by omega
  have fits (t) (ht : t ∈ Icc 1 D) : b t ≤ D :=
    (le t ht).trans ((single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) ht).trans count)
  refine ⟨signal_match hs here le fits r (stride_pos (by omega) _) keep,?_⟩
  have small := fits_wave hd long (fits _ hs)
  have ctrl := signal_control hs r count pos size (stride n (b s))
  refine Patch.weaken (B := (s.totient:ℝ) * (B * (2/(stride n (b s):ℝ))^(b s)))
    ⟨(project_degree _).trans_lt (ctrl.1.degree.trans_lt small),projection_mass ctrl.1 small,
     fun i _ => (ctrl.2.project i).trans (half_bound hn (by positivity))⟩ ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (stride_loss (by omega) _) pos) (by positivity)

end
end LocalXII
