import Arithmetic.Boundary

/-! A common majorant on the product grid for both the kept part of
a dual row and each missing coefficient. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k n T J L i j : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {u : ℕ → ℝ} {Z : ℝ}

theorem Cut.signal_period (hc : Cut s t L) (Q : Amplitudes) (x : ℝ) :
    Function.Periodic (signal t Q x) L := by
  intro j
  exact sum_congr rfl fun z hz => by rw [pow_add,hc.fixed hz,mul_one]

theorem Cut.grid_eq (hc : Cut s t L) (hL : L ∣ J) (Q : Amplitudes) (T i j : ℕ) :
    signal t Q (Margin.node T i) (i*J+j) = gridSignal t Q T i j := by
  obtain ⟨a,rfl⟩ := hL
  rw [gridSignal,show i*(L*a)+j = j + (↑(i*a:ℕ):ℕ)*L by ring]
  exact (hc.signal_period _ _).nat_mul _ j

theorem SupportRow.envelope_sum (hq : SupportRow m k n s Q) (hs : Roster m k s)
    (h : Grid n T J) (hL : L ∣ J) :
    gridSum T J (fun i j => envelope m L (signal s Q (Margin.node T i)) (i*J+j)) ≤
      n + (m:ℝ)^290*J := by
  let w := fun d => ‖(sieve m).coeff d‖
  let U := fun d => gridSum T J (fun i j => ‖signal s Q (Margin.node T i) (i*J+j+L*d)‖)
  let A := n + (m:ℝ)^290*J
  let D := range ((sieve m).natDegree+1)
  have he : gridSum T J (fun i j => envelope m L (signal s Q (Margin.node T i)) (i*J+j)) =
      ∑ d ∈ D, w d * U d := by
    simp only [envelope,w,U,gridSum,mul_sum]
    rw [sum_comm (s := D)]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he]
  have hu (d : ℕ) (hd : d ∈ D) : U d ≤ A :=
    hq.frozen_sum hs h (Nat.mul_le_mul (Nat.le_of_dvd h.cols hL)
      ((Nat.le_of_lt_succ (mem_range.mp hd)).trans (sieve_control m).degree))
  have ha : 0 ≤ A := add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  calc _
      ≤ ∑ d ∈ D, w d * A := sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hu d hd) (norm_nonneg _)
    _ = (∑ d ∈ D, w d) * A := (sum_mul _ _ _).symm
    _ ≤ A := mul_le_of_le_one_left ha (sieve_mass m)

theorem Charge.grid (hZ : Charge m n s t Q L Z) (hc : Cut s t L)
    (hq : SupportRow m k n s Q) (hs : Roster m k s) (h : Grid n T J) (hL : L ∣ J) :
    gridSum T J (fun i j => max ‖gridSignal t Q T i j‖ Z) ≤ n + (m:ℝ)^290*J := by
  refine le_trans (grid_le ?_) (hq.envelope_sum hs h hL)
  intro i _ j _
  rw [← hc.grid_eq hL]
  exact hZ.dominated _ _

theorem Scaled.slot_error (hq : Scaled m k s Q) (hs : Roster m k s)
    (hc : Cut s t L) (h : Grid n T J) (hL : L ∣ J) (hu : ∀ j < n, |u j| ≤ 1)
    (hi : i < T) (hj : j < J) :
    u (i*J+j) * (sample t Q n (i*J+j)).re ≤
      table J u i j * (gridSignal t Q T i j).re + ((m:ℝ)^200*(2*J))/n := by
  rw [table_at _ _ hj,← hc.grid_eq hL,← sub_le_iff_le_add',← mul_sub]
  have he := hq.lip hs hc.sub (node_mem (h.slot hi hj)) (node_mem hi) (i*J+j)
  rw [abs_sub_comm] at he
  refine (le_abs_self _).trans ?_
  rw [abs_mul,← Complex.sub_re]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hu _ (h.slot hi hj))).trans
  apply (Complex.abs_re_le_norm _).trans
  refine he.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.close hi hj) (pow_nonneg (Nat.cast_nonneg _) _)

theorem Scaled.value (hq : Scaled m k s Q) (hs : Roster m k s)
    (hc : Cut s t L) (h : Grid n T J) (hL : L ∣ J) (hu : ∀ j < n, |u j| ≤ 1) :
    functional t Q n u ≤ Arithmetic.value t Q T J (table J u) + (m:ℝ)^290 * J := by
  have ha : 0 ≤ (m:ℝ)^200 := pow_nonneg (Nat.cast_nonneg _) _
  have hb (j : ℕ) (hj : j < n) :
      u j * (sample t Q n j).re ≤ (m:ℝ)^200 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu j hj)).trans
      ((Complex.abs_re_le_norm _).trans (hq.norm hs hc.sub (node_mem hj) j))
  have ht := h.tail ha hb
  have he := grid_le (fun i hi j hj => hq.slot_error hs hc h hL hu hi hj)
  rw [grid_add] at he
  have hc' := h.budget (mul_nonneg ha (by positivity : 0 ≤ 2*(J:ℝ)))
  have hh := ht.trans (add_le_add (he.trans (add_le_add le_rfl hc')) le_rfl)
  have hv := absorb_const (i := 1) (j := 200) (n := 290) hs.room.1
    (by norm_num : (3:ℝ) ≤ _) (by decide)
  unfold functional Arithmetic.value
  linarith only [hh,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) J)]

end
end Arithmetic
