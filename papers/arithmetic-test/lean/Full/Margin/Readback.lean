import Margin.Box

noncomputable section

open Finset Margin
open scoped ComplexConjugate

namespace Margin.Readback

variable {ι : Type*} [Fintype ι] {F : Family ι} {N n b : ℕ} {u w : ℕ → ℝ} {K A B : ℝ}

/-- Form the coefficients of the powers of j in the variable x=(j+1)/N. -/
def basis (N r d : ℕ) : ℂ := (N : ℂ)^d * (-1)^(r-d) * r.choose d

theorem powers {r D : ℕ} (hN : 0 < N) (hr : r ≤ D) (j : ℕ) :
    (∑ d ∈ range (D+1), basis N r d * (node N j : ℂ)^d) = (j : ℂ)^r := by
  have hp : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N : ℂ) * (node N j : ℂ) + (-1) = j := by
    simp only [node, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, mul_div_cancel₀ _ hp]
    ring
  calc
    _ = ∑ d ∈ range (r+1), basis N r d * (node N j : ℂ)^d := by
      symm
      refine sum_subset (range_mono (Nat.add_le_add_right hr _)) ?_
      intro d _ hd
      rw [mem_range] at hd
      simp [basis, Nat.choose_eq_zero_of_lt (by omega : r < d)]
    _ = ((N : ℂ) * (node N j : ℂ) + (-1)) ^ r := by
      rw [add_pow]
      exact sum_congr rfl fun d _ => by rw [basis, mul_pow]; ring
    _ = _ := by rw [he]

def row (F : Family ι) (g : ι → ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i, F.phase i ^ j * ∑ r ∈ range (F.cap i + 1), g i r * (j : ℂ)^r

def score (F : Family ι) (g : ι → ℕ → ℂ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑ i, ∑ r ∈ range (F.cap i + 1), g i r * F.moment N u i r).re

theorem read (F : Family ι) (g : ι → ℕ → ℂ) (N : ℕ) (w : ℕ → ℝ) :
    score F g N w = ∑ j ∈ range N, w j * (row F g j).re := by
  suffices z : (∑ i, ∑ r ∈ range (F.cap i + 1), g i r * F.moment N w i r) =
      ∑ j ∈ range N, (w j : ℂ) * row F g j by
    rw [score, z, Complex.re_sum]
    exact sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  simp only [row, Family.moment, mul_sum]
  rw [sum_comm (s := range N)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => by ring

def change (F : Family ι) (N : ℕ) (g : ι → ℕ → ℂ) (i : ι) (d : ℕ) : ℂ :=
  ∑ r ∈ range (F.cap i + 1), g i r * basis N r d

theorem rebase (F : Family ι) (g : ι → ℕ → ℂ) (hN : 0 < N) (j : ℕ) :
    (∑ i, F.phase i ^ j * (F.rows (change F N g) i).eval (node N j)) = row F g j := by
  unfold row
  refine sum_congr rfl fun i _ => congrArg (F.phase i ^ j * ·) ?_
  simp only [Family.rows, Column.eval, change, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [← powers hN (Nat.le_of_lt_succ (mem_range.mp hr)) j, mul_sum]
  exact sum_congr rfl fun d _ => by ring

structure Closed (F : Family ι) (e : Equiv.Perm ι) : Prop where
  phase : ∀ i, F.phase (e i) = conj (F.phase i)
  cap : ∀ i, F.cap (e i) = F.cap i

variable {e : Equiv.Perm ι}

theorem reflected (cl : Closed F e) (g : ι → ℕ → ℂ) (j : ℕ) :
    row F (fun i r => conj (g (e i) r)) j = conj (row F g j) := by
  rw [row, row, map_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [cl.phase, cl.cap, map_sum, map_mul, map_pow, starRingEnd_self_apply,
    map_natCast]

theorem realize (cl : Closed F e) (g : ι → ℕ → ℂ) (hN : 0 < N) (t : ℝ) :
    ∃ c, Represents N (F.rows c) (fun j => t * (row F g j).re) := by
  let f := fun (i : ι) (r : ℕ) => conj (g (e i) r)
  let a := fun (i : ι) (r : ℕ) => (t : ℂ) / 2 * (g i r + f i r)
  refine ⟨change F N a, ?_⟩
  intro j _
  change _ = ∑ i, F.phase i ^ j * (F.rows (change F N a) i).eval (node N j)
  rw [rebase F a hN]
  have z : row F a j = (t : ℂ) / 2 * (row F g j + row F f j) := by
    simp only [row, a, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun r _ => by ring
  rw [z, show row F f j = _ from reflected cl g j, Complex.add_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Strict separation in the coordinates of the original power moments.
There is no normalizing or polynomial representation clause here. -/
def Raw (F : Family ι) (N : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  (¬ ∃ v, InBox N B v ∧ SameData F N v w) →
    ∃ g, ∀ v, InBox N B v → score F g N v < score F g N w

theorem normalize (cl : Closed F e) (hN : 0 < N) (hB : 0 ≤ B)
    (raw : Raw F N w B) : Separation F N w B := by
  intro hn
  obtain ⟨g, hg⟩ := raw hn
  let y := fun j => (row F g j).re
  have above : ∀ v, InBox N B v → (∑ j ∈ range N, v j * y j) <
      ∑ j ∈ range N, w j * y j := by
    intro v hv
    simpa only [read, y] using hg v hv
  have pos : 0 < ∑ j ∈ range N, |y j| := by
    have hz := above (fun _ => 0) (by intro j _; simpa using hB)
    by_contra ht
    have h0 := le_antisymm (not_lt.mp ht) (sum_nonneg fun j _ => abs_nonneg (y j))
    have hj := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ range N) => abs_nonneg (y j))).mp h0
    have hzw : (∑ j ∈ range N, w j * y j) = 0 :=
      sum_eq_zero fun j h => by rw [abs_eq_zero.mp (hj j h), mul_zero]
    simp [hzw] at hz
  let t := (N : ℝ) / ∑ j ∈ range N, |y j|
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨c, hc⟩ := realize cl g hN t
  refine ⟨c, fun j => t * y j, hc, ?_, ?_⟩
  · simp only [Normalized, abs_mul, abs_of_pos ht, ← mul_sum]
    exact div_mul_cancel₀ _ pos.ne'
  · intro v hv
    have hh := mul_lt_mul_of_pos_left (above v hv) ht
    simpa only [mul_sum, mul_left_comm] using hh

/-- The box conclusion in the coordinates of the ordinary powers j^r. -/
theorem contracted (cl : Closed F e) (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (low : ∀ i, ∀ r < F.cap i, (∑ j ∈ range n, (u j : ℂ) * (F.phase i)^j * (j : ℂ)^r) = 0)
    (hK : 0 < K) (est : EdgeEstimate F (width n b) b K)
    (ha : 1 + K * (1 + Real.log (width n b)) ≤ A)
    (raw : Raw F (width n b) (pad n b u) (1 - rho (width n b) b / A)) :
    ∃ v : ℕ → ℝ, (∀ j < n + 2*b, |v j| ≤ 1 - (b : ℝ) / ((n + 2*b : ℕ) * A)) ∧
      ∀ i, ∀ r ≤ F.cap i,
      (∑ j ∈ range (n+2*b), (v j : ℂ) * (F.phase i)^j * (j : ℂ)^r) =
        ∑ j ∈ range n, (u j : ℂ) * F.phase i ^ (b+j) * ((b+j : ℕ) : ℂ)^r := by
  have hl := logFactor_pos (width_pos n hb)
  have he : 1 ≤ A := le_trans (le_add_of_nonneg_right (mul_nonneg hK.le hl.le)) ha
  have hB := sub_nonneg.mpr (div_le_self (rho_pos (width_pos n hb) hb).le he |>.trans
    (rho_le n hb))
  obtain ⟨v, hv, hs⟩ := inward hb hu (F := F) low hK est ha
    (normalize cl (width_pos n hb) hB raw)
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    simpa only [rho, width, div_div] using hv j hj
  · intro i r hr
    refine (hs i r hr).trans ?_
    unfold Family.moment
    rw [restrict_sum (n := n) (b := b) (by
      intro i hi
      rw [outside hi, Complex.ofReal_zero, zero_mul, zero_mul]), reindex]
    exact sum_congr rfl fun j hj => by rw [inside_shift b (mem_range.mp hj)]

end Margin.Readback
