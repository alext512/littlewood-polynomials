import Margin.Bound

noncomputable section

open Finset

namespace Margin

/-- A fixed list of frequency/degree pairs. At one use k-1 and at a
retained primitive root use its b_d. -/
structure Family (ι : Type*) where
  phase : ι → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  cap : ι → ℕ

variable {ι : Type*}

def Family.rows (F : Family ι) (c : ι → ℕ → ℂ) (i : ι) : Column :=
  ⟨F.phase i, F.unit i, F.cap i, c i⟩

def Family.moment (F : Family ι) (N : ℕ) (u : ℕ → ℝ) (i : ι) (r : ℕ) : ℂ :=
  ∑ j ∈ range N, (u j : ℂ) * (F.phase i)^j * (j : ℂ)^r

def SameData (F : Family ι) (N : ℕ) (v w : ℕ → ℝ) : Prop :=
  ∀ i, ∀ r ≤ F.cap i, F.moment N v i r = F.moment N w i r

def InBox (N : ℕ) (B : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ j < N, |v j| ≤ B

variable [Fintype ι]

/-- Separation and representation are inputs. If the data are outside the
image of the box, a real normalized column functional strictly separates them. -/
def Separation (F : Family ι) (N : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  (¬ ∃ v, InBox N B v ∧ SameData F N v w) →
    ∃ c h, Represents N (F.rows c) h ∧ Normalized N h ∧
      ∀ v, InBox N B v → (∑ j ∈ range N, v j * h j) < ∑ j ∈ range N, w j * h j

/-- Uniform in the polynomial coefficients, with one constant K. -/
def EdgeEstimate (F : Family ι) (N b : ℕ) (K : ℝ) : Prop :=
  ∀ c h, Represents N (F.rows c) h → Normalized N h → Endpoint b K (F.rows c) h

def corner (B : ℝ) (h : ℕ → ℝ) (j : ℕ) := if 0 ≤ h j then B else -B

theorem corner_in (N : ℕ) {B : ℝ} (hb : 0 ≤ B) (h : ℕ → ℝ) :
    InBox N B (corner B h) := by
  intro j _
  unfold corner
  split <;> simp [abs_of_nonneg hb]

theorem corner_value (N : ℕ) (B : ℝ) (h : ℕ → ℝ) :
    (∑ j ∈ range N, corner B h j * h j) = B * ∑ j ∈ range N, |h j| := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold corner
  split
  next hp => rw [abs_of_nonneg hp]
  next hn => rw [abs_of_neg (not_le.mp hn), neg_mul, mul_neg]

variable {F : Family ι} {n b : ℕ} {u : ℕ → ℝ} {K A : ℝ}

/-- The real inward box implication at an explicit majorant A. All moments
through the top retained degree of each column agree with the padded target. -/
theorem inward (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (low : ∀ i, ∀ r < F.cap i, F.moment n u i r = 0)
    (hK : 0 < K) (est : EdgeEstimate F (width n b) b K)
    (ha : 1 + K * logFactor (width n b) ≤ A)
    (sep : Separation F (width n b) (pad n b u) (1 - rho (width n b) b / A)) :
    ∃ v, InBox (width n b) (1 - rho (width n b) b / A) v ∧
      SameData F (width n b) v (pad n b u) := by
  by_contra hn
  obtain ⟨c, h, hr, hh, above⟩ := sep hn
  have lower : ∀ i, Lower n u (F.rows c i) := low
  have hp := rho_pos (width_pos n hb) hb
  have hlog := logFactor_pos (width_pos n hb)
  have he : rho (width n b) b / A ≤ gain (width n b) b K :=
    div_le_div_of_nonneg_left hp.le (by positivity) ha
  have hd := (gain_bounds n hb hK).2
  have hpos := sub_nonneg.mpr (he.trans hd)
  have hstrict := above _ (corner_in (width n b) hpos h)
  rw [corner_value] at hstrict
  have hsum : 0 ≤ ∑ j ∈ range (width n b), |h j| := sum_nonneg fun _ _ => abs_nonneg _
  have hs := support hb hu lower hr hh hK (est c h hr hh)
  exact (not_le_of_gt hstrict) (hs.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) hsum))

end Margin
