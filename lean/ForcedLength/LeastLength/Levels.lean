import LeastLength.Cutoff
import LeastLength.Cost

namespace LeastLength
open Finset

/-! The two sums in the paper range over every odd prime power.
The cap used to construct their finite index sets is immaterial
by the membership theorems below. -/

noncomputable section

variable {k : ℕ} {r : Row} {v x : ℝ}

theorem log_two_pos : 0 < Real.log 2 / 2 :=
  half_pos (Real.log_pos (by norm_num))

theorem outside (hk : 0 < k) (h : Valid r) (hu : cutoff k < power r) :
    price k r < Real.log 2 / 2 := by
  have a := (flip_iff _ (by decide : 0 < (2 : ℕ)) h).mp (excluded hk h hu)
  have he : price (2*k) r = 2 * price k r := by
    rw [price, price, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_assoc]
  rw [he, Nat.cast_ofNat] at a
  linarith

theorem floor_bound (hk : 0 < k) : Real.log 2 / 2 < (chart hk).mu := by
  have h := (chart hk).entry_le (anchor hk)
  refine lt_of_lt_of_le (lt_min ?_ ?_) h
  · have c : ph (3,1) = 2 := by decide
    have d : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have e : (1 : ℝ) ≤ k := by exact_mod_cast hk
    change Real.log 2 / 2 < price k (3,1)
    rw [price, c]
    change Real.log 2 / 2 < (k : ℝ) * Real.log (↑(3:ℕ)) / ↑(2:ℕ)
    push_cast
    nlinarith [log_two_pos]
  · change Real.log 2 / 2 < Real.log (↑(3:ℕ))
    push_cast
    linarith [log_two_pos, Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)]

theorem cap_exists (v : ℝ) : ∃ K : ℕ, 0 < K ∧ v < K / (Real.log 2 / 2) := by
  obtain ⟨K,h⟩ := exists_nat_gt (max 0 (v * (Real.log 2 / 2)))
  refine ⟨K,?_,(lt_div_iff₀ log_two_pos).mpr ((le_max_right _ _).trans_lt h)⟩
  have : (0 : ℝ) < K := (le_max_left _ _).trans_lt h
  exact_mod_cast this

def cap (v : ℝ) := Classical.choose (cap_exists v)

theorem covered (hr : Valid r) (h : threshold r ≤ v) : r ∈ box (cap v) := by
  have spec : 0 < cap v ∧ v < cap v / (Real.log 2 / 2) := Classical.choose_spec (cap_exists v)
  have lt := (strict_cross (cap v) hr log_two_pos).mpr (h.trans_lt spec.2)
  exact mem_box.mpr ⟨hr,le_of_not_gt (fun bad => not_le_of_gt (outside spec.1 hr bad) lt.le)⟩

def below (v : ℝ) := (box (cap v)).filter (fun r => threshold r < v)
def through (v : ℝ) := (box (cap v)).filter (fun r => threshold r ≤ v)

theorem mem_below : r ∈ below v ↔ Valid r ∧ threshold r < v :=
  mem_filter.trans ⟨fun h => ⟨(mem_box.mp h.1).1,h.2⟩,fun h => ⟨covered h.1 h.2.le,h.2⟩⟩

theorem mem_through : r ∈ through v ↔ Valid r ∧ threshold r ≤ v :=
  mem_filter.trans ⟨fun h => ⟨(mem_box.mp h.1).1,h.2⟩,fun h => ⟨covered h.1 h.2,h.2⟩⟩

def minus (v : ℝ) := ∑ r ∈ below v, weight r
def plus (v : ℝ) := ∑ r ∈ through v, weight r

theorem before {w : ℝ} (h : v < w) : plus v ≤ minus w :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_below.mpr ⟨(mem_through.mp hi).1,(mem_through.mp hi).2.trans_lt h⟩)
    (fun _ hi _ => (mem_below.mp hi).1.weight_pos.le)

theorem ordered {w : ℝ} (h : v ≤ w) : minus v ≤ minus w :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_below.mpr ⟨(mem_below.mp hi).1,(mem_below.mp hi).2.trans_le h⟩)
    (fun _ hi _ => (mem_below.mp hi).1.weight_pos.le)

theorem strict_full (hk : 0 < k) (hx : Real.log 2 / 2 ≤ x) :
    (chart hk).strict x = below (k/x) := by
  ext i
  rw [Graph.strict, mem_filter, mem_below]
  change i ∈ box k ∧ x < price k i ↔ _
  constructor
  · rintro ⟨hi,h⟩
    have hv := (mem_box.mp hi).1
    exact ⟨hv,(strict_cross _ hv (log_two_pos.trans_le hx)).mp h⟩
  · rintro ⟨hv,h⟩
    have a := (strict_cross k hv (log_two_pos.trans_le hx)).mpr h
    exact ⟨mem_box.mpr ⟨hv,le_of_not_gt fun bad =>
      not_le_of_gt ((outside hk hv bad).trans_le hx) a.le⟩,a⟩

theorem closed_full (hk : 0 < k) (hx : Real.log 2 / 2 ≤ x) :
    (chart hk).closed x = through (k/x) := by
  ext i
  rw [Graph.closed, mem_filter, mem_through]
  change i ∈ box k ∧ x ≤ price k i ↔ _
  constructor
  · rintro ⟨hi,h⟩
    have hv := (mem_box.mp hi).1
    exact ⟨hv,(closed_cross _ hv (log_two_pos.trans_le hx)).mp h⟩
  · rintro ⟨hv,h⟩
    have a := (closed_cross k hv (log_two_pos.trans_le hx)).mpr h
    exact ⟨mem_box.mpr ⟨hv,le_of_not_gt fun bad =>
      not_le_of_gt ((outside hk hv bad).trans_le hx) a⟩,a⟩

end

end LeastLength
