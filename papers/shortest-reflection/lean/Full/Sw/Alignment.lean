import Sw.Tally
import Sw.Gross

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {s : Frame} {n k G r D R : ℕ} {u U w : Seq ℝ}
  {g : Seq ℤ} {bad : Finset ℕ} {A S : ℤ[X]}

def Aligned (s : Frame) (k n : ℕ) (w : Seq ℝ) (A : ℤ[X]) :=
  ∀ U : Seq ℝ, act (s.complete k) U = 0 →
    ∑ i ∈ range n, (w i - (A.coeff i:ℝ)) * U i = 0

def Matched.bias (h : Matched s k n D R S) : Seq ℝ :=
  fun i => (h.Z.coeff i:ℝ) / h.cost

theorem Matched.bias_bound (h : Matched s k n D R S) (p : 0 < D) (i : ℕ) :
    |h.bias i| ≤ (R:ℝ)/D := by
  have pos : (0:ℝ) < h.cost := by exact_mod_cast h.positive
  have b : (D:ℝ)*|(h.Z.coeff i:ℝ)| ≤ h.cost*R := by exact_mod_cast h.flat i
  rw [bias,abs_div,abs_of_pos pos,div_le_div_iff₀ pos (by positivity)]
  simpa only [mul_comm] using b

theorem Matched.alignment (h : Matched s k n D R S) :
    Aligned s k n h.bias h.A := by
  intro U hu
  have a := act_kill h.agrees hu
  rw [act_sub,sub_eq_zero,act_mul] at a
  have b := congrFun a 0
  rw [act_C,act_range h.Z U 0 h.lenZ,act_range h.A U 0 h.lenA] at b
  simp only [zero_add] at b
  have pos : (0:ℝ) < h.cost := by exact_mod_cast h.positive
  simp_rw [sub_mul,bias,div_mul_eq_mul_div]
  rw [sum_sub_distrib,←sum_div,b, mul_div_cancel_left₀ _ pos.ne',sub_self]

theorem Aligned.on_range (h : Aligned s k n w A)
    (hu : ∀ i < n, U i = u i) (a : act (s.complete k) U = 0) :
    ∑ i ∈ range n, w i*u i = ∑ i ∈ range n, (A.coeff i:ℝ)*u i := by
  rw [←sub_eq_zero,←sum_sub_distrib]
  exact (sum_congr rfl fun i hi => by rw [←sub_mul,←hu _ (mem_range.mp hi)]).trans (h U a)

theorem Parity.sign (h : Parity n A) (i : ℕ) (hi : i < n) :
    ∃ z : ℤ, A.coeff i - 1 = 2*z := by
  obtain ⟨T,eq⟩ := h
  have t := congrArg (fun P : ℤ[X] => P.coeff i) eq
  have l : layer n 1 = poly n (fun _ => 1) := by simp [layer,poly,Obstruction.polynomial]
  dsimp only at t
  rw [coeff_sub,coeff_C_mul,l,Obstruction.polynomial_coeff n _ _ hi] at t
  exact ⟨T.coeff i,t⟩

theorem Parity.sum (h : Parity n A) (g : Seq ℤ) :
    ∃ z : ℤ, (∑ i ∈ range n, (A.coeff i:ℝ)*(g i:ℝ)) -
      ∑ i ∈ range n, (g i:ℝ) = 2*z := by
  have d : (2:ℤ) ∣ (∑ i ∈ range n, A.coeff i*g i) - ∑ i ∈ range n, g i := by
    rw [←sum_sub_distrib]
    apply dvd_sum
    intro i hi
    rw [←sub_one_mul]
    exact dvd_mul_of_dvd_left (h.sign i (mem_range.mp hi)) _
  obtain ⟨z,e⟩ := d
  exact ⟨z,by exact_mod_cast e⟩

end
end Shortest.Frequency
