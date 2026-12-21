import Arithmetic.LemmaTwo

/-! Full-grid centering at the half-open interval. At a tie, sign reversal
fixes the chosen representative while preserving its square. -/
namespace Arithmetic.Grid
open Finset
noncomputable section

def center (x : ℝ) : ℝ := x - ⌊x+1/2⌋
def centeredGrid (B : ℕ → ℝ) := fun j => center (B j)

variable {m n k b : ℕ} {a x : ℝ} {B : ℕ → ℝ}

theorem centered_bounds (x : ℝ) : -(1/2) ≤ center x ∧ center x < 1/2 := by
  unfold center
  constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem center_neg_tie (h : center x = -(1/2)) : center (-x) = -(1/2) := by
  unfold center at *
  have he : ⌊-x+1/2⌋ = 1 - ⌊x+1/2⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [he]
  push_cast
  linarith

theorem center_neg_off (h : center x ≠ -(1/2)) : center (-x) = -center x := by
  have h1 := (centered_bounds x).1.lt_of_ne (Ne.symm h)
  have h2 := (centered_bounds x).2
  unfold center at *
  have he : ⌊-x+1/2⌋ = -⌊x+1/2⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [he,Int.cast_neg]
  ring

theorem center_sign_sq (k : ℕ) (x : ℝ) :
    center ((-1:ℝ)^k * x) ^ 2 = center x ^ 2 := by
  rcases neg_one_pow_eq_or ℝ k with h|h
  · rw [h,one_mul]
  · rw [h,neg_one_mul]
    by_cases he : center x = -(1/2)
    · rw [center_neg_tie he,he]
    · rw [center_neg_off he,neg_sq]

theorem center_sign (k : ℕ) (h : |center x| < 1/2) :
    center ((-1:ℝ)^k * x) = (-1:ℝ)^k * center x := by
  rcases neg_one_pow_eq_or ℝ k with e|e
  · rw [e,one_mul,one_mul]
  · rw [e,neg_one_mul,neg_one_mul,center_neg_off (abs_lt.mp h).1.ne']

theorem centered_sum (h : Reflects (b+b) k B) :
    ∑ i ∈ range (b+b), (centeredGrid B i)^2 = 2 * ∑ i : Fin b, (centeredGrid B i)^2 := by
  rw [sum_halves,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [centeredGrid,centeredGrid,h _ (by omega),center_sign_sq,two_mul]

theorem centered_close (hc : CloseGrid m n k a)
    (hB : BaseSpan m n k (retained m k a) B)
    (he : ∑ i ∈ range n, (centeredGrid B i)^2 ≤
      4 * modeCost m k (retained m k a) / (delta m a / 16)) :
    (∀ i < n, |centeredGrid B i| ≤ 1/(64 * modeCost m k (retained m k a))) ∧
      EnlargedSpan m n k (retained m k a) (centeredGrid B) := by
  refine hc _ B (fun i => -⌊B i + 1/2⌋) hB ?_ ?_ he
  · intro i _
    rw [centeredGrid,center,Int.cast_neg,sub_eq_add_neg]
  · intro i _
    exact abs_le.mpr ⟨(centered_bounds _).1,(centered_bounds _).2.le⟩

theorem no_tie {y : ℝ} {s : Finset ℕ}
    (h : |y| ≤ 1/(64 * modeCost m k s)) : |y| < 1/2 := by
  have hz : 1 ≤ modeCost m k s :=
    LocalFourier.size_one _ (LocalFourier.modulus_pos _ _)
  exact h.trans_lt (one_div_lt_one_div_of_lt (by norm_num) (by linarith))

end
end Arithmetic.Grid
