import Symmetry.Box
import Obstruction.Obstruction

namespace Symmetry.Explicit
open Finset

/-! Numeric data of the explicit length. No sequence of this length is enumerated. -/

def lcmTo : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (lcmTo i) (i+1)

theorem lcmTo_dvd_iff (d m : ℕ) :
    lcmTo d ∣ m ↔ ∀ i, 0 < i → i ≤ d → i ∣ m := by
  induction d with
  | zero =>
    rw [lcmTo]
    exact ⟨fun _ i hi le => False.elim (by omega), fun _ => one_dvd m⟩
  | succ d ih =>
    rw [lcmTo]
    constructor
    · intro h i hi le
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact (Nat.dvd_lcm_right _ _).trans h
      · exact ih.mp ((Nat.dvd_lcm_left _ _).trans h) _ hi (by omega)
    · intro h
      exact Nat.lcm_dvd (ih.mpr fun i hi le => h i hi (by omega))
        (h _ (Nat.succ_pos d) le_rfl)

def n : ℕ := 286796029879408133156588396987420710120602205436581193369040039197931714059928993792000
def B : ℕ := 117671955487901874837890815641362681946988303003141220897970719568000
def L : ℕ := B / 29
def A : ℕ := 4096 * L
def b : ℕ := n - 1628 * (B - 1)

set_option maxRecDepth 4096 in
theorem period : B = lcmTo 161 := by decide +kernel

theorem period_spec (m : ℕ) :
    B ∣ m ↔ ∀ i, 0 < i → i ≤ 161 → i ∣ m := by
  rw [period, lcmTo_dvd_iff]

theorem parameters :
    B = 29*L ∧ 0 < L ∧ L.Coprime 29 ∧ 0 < b ∧ A ∣ n ∧ n % 29 = 18 ∧
    3*29^59 ≤ 2*n ∧ 3*n < 5*29^59 ∧ 4*29^59 ≤ 3*b ∧ 1628*L+29 ≤ n ∧
    2^287 < n ∧ n < 2^288 ∧ B < 2^227 ∧ 2^48 < n / (3*1628*B) := by
  decide +kernel

theorem first_length : IsLeast {x : ℕ | A ∣ x ∧ x%29 = 18 ∧ 3*29^59 ≤ 2*x} n := by
  constructor
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rintro x ⟨⟨q, rfl⟩, hr, hlo⟩
    rcases lt_trichotomy q 17255923801613105 with h|h|h
    · have lt : 2 * (A * 17255923801613104) < 3*29^59 := by decide +kernel
      exact False.elim (not_le_of_gt lt (hlo.trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A (by omega)))))
    · subst q
      exact False.elim ((by decide +kernel : A * 17255923801613105 % 29 ≠ 18) hr)
    · exact (show n ≤ A*17255923801613106 by decide +kernel).trans
        (Nat.mul_le_mul_left A h)

/-! The estimates below only bound the two supplied norm values. Computing
the actual coefficient norms and proving attainment at n are separate steps. -/

def rExponent (i : ℕ) := (1628 * (166-i)+6900) / 13695
def vExponent (i : ℕ) := 29-i

def total (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range d).map (fun i => f (i+1))).sum

set_option maxRecDepth 4096 in
theorem products :
    total 165 rExponent = 1628 ∧ total 165 (fun i => i*rExponent i) = 90645 ∧
    0 < rExponent 29 ∧ rExponent 162 = 0 ∧ rExponent 163 = 0 ∧
    rExponent 164 = 0 ∧ rExponent 165 = 0 ∧
    total 28 vExponent = 406 ∧ total 28 (fun i => i*vExponent i) = 4060 := by
  decide +kernel

theorem margins :
    26*1628*1629/2 + 1628 + 27*29 < 2^26+1 ∧
    4*(1628+29)*1628*288 < 2^32 ∧
    48177775801782125908080184 < 2^86 ∧ 8448006867730136622612 < 2^73 ∧
    29*1628 < n/2 ∧ 29+(4*4060+4)*L < n/2 ∧ B+n/3 < n/2 ∧
    47*33 > 1541 ∧ 47*5 > 210 ∧ 2^215 < 29^52 ∧
    5*29+1628*B < n/2 ∧ 2^270 < n/(12*29) ∧ 29+5*29*(n/(12*29)) < n/2 := by
  decide +kernel

open Obstruction

theorem layout : Layout n 58 :=
  from_length (by decide +kernel) (.inl (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- At the printed length every order is at most 1628. A sign word at
this bound is asymmetric and has exactly one of four possible profiles. -/
theorem obstruction_at_n :
    (∀ k, Attainable n k → k ≤ 1628) ∧
    (¬ ∃ u, Signs n u ∧ Order n u 1628 ∧ Reflected n 1628 u) ∧
    candidates.card = 4 ∧
    (∀ u, Signs n u → Order n u 1628 →
      Exact n u 1628 ∧ ¬Symmetric n u ∧
      ∃! S, S ∈ candidates ∧ Reads 29 n 58 u (vector n S)) := by
  refine ⟨?_, no_reflection layout, candidates_card, fun _ hs ho => at_bound layout hs ho⟩
  rintro k ⟨u,hs,ho⟩
  exact upper layout hs ho

/-- Bounded real means for each of the four profiles at the printed length.
These are real numbers, and this result does not supply a sign word. -/
theorem means_at_n (S : Search.Choice) (hs : S ∈ candidates) :
    ∃ w : ℕ → ℝ, (∀ j, |w j| ≤ 3/4) ∧
      (∀ u : ℕ → ℝ, act (delta L ^ 1628) u = 0 → ∑ j ∈ range n, w j*u j = 0) ∧
      (∀ u : ℕ → ℝ, (∀ j, u (j+29) = u j) →
        ∑ j ∈ range n, w j*u j =
          (29:ℝ)^58 * ∑ i ∈ range 29, (vector n S i : ℝ)*u i) := by
  have ha := admissible layout hs
  exact box_means (b := b) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (vector n S) (fun _ hi => abs_le.mpr (short_value ha layout hi)) ha.balance

end Symmetry.Explicit
