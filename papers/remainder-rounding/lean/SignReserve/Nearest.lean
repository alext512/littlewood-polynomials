import SignReserve.Vertex
import SignReserve.Spanner

namespace SignReserve
open Finset
noncomputable section

def near (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem near_bit (x : ℝ) : Bit (near x) := by
  unfold near
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem near_diff {x : ℝ} (h : |x| ≤ 1) :
    |x - (near x:ℝ)| ≤ if |x| < 1 then 1 else 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  by_cases neg : x < 0
  · have ab := abs_of_neg neg
    rw [near,if_pos neg,Int.cast_neg,Int.cast_one,ab,abs_of_nonneg (by linarith)]
    split <;> linarith
  · have ab := abs_of_nonneg (le_of_not_gt neg)
    rw [near,if_neg neg,Int.cast_one,ab,abs_of_nonpos (by linarith)]
    split <;> linarith

variable {r n : ℕ} {S : Finset ℕ} {V : ℕ → ZV r} {f : ℕ → ℝ} {a v : ZV r}

theorem half_light (sub : S ⊆ range n) (y : ℕ → ℝ)
    (mass : ∑ i ∈ S, |y i| ≤ (r:ℝ))
    (eq : ∑ i ∈ S, y i • realCol V i = toR ((2:ℤ) • v)) : Light V n v := by
  let z (i) := if i ∈ S then y i else 0
  have zh (i) (hi : i ∈ S) : z i = y i := if_pos hi
  have mass' : ∑ i ∈ range n, |z i| ≤ (r:ℝ) := by
    rw [← sum_subset sub (fun i _ hi => by simp [z,hi])]
    exact le_trans (le_of_eq (sum_congr rfl fun i hi => by rw [zh i hi])) mass
  have rep : ∑ i ∈ range n, z i • realCol V i = (2:ℝ) • toR v := by
    rw [← sum_subset sub (fun i _ hi => by simp [z,hi])]
    rw [toR_smul,Int.cast_ofNat] at eq
    exact (sum_congr rfl fun i hi => by rw [zh i hi]).trans eq
  refine ⟨fun i => (2:ℝ)⁻¹ * z i,?_,?_⟩
  · simp only [abs_mul,abs_inv,← Finset.mul_sum]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2),inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  · simp only [mul_smul,← Finset.smul_sum,rep]
    exact inv_smul_smul₀ (by norm_num) _

/-- This covers every exterior representative with at most r free coordinates. -/
theorem nearest_light (sub : S ⊆ range n) (cap : ∀ i ∈ S, |f i| ≤ 1)
    (rep : ∑ i ∈ S, f i • realCol V i = toR a) (few : (interior S f).card ≤ r)
    (even : a - ∑ i ∈ S, near (f i) • V i = (2:ℤ) • v) :
    Light V n v := by
  refine half_light sub (fun i => f i - (near (f i):ℝ)) ?_ ?_
  · apply (sum_le_sum (fun i hi => near_diff (cap i hi))).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast few
  · rw [←even,toR_sub,toR_sum]
    simp only [sub_smul,sum_sub_distrib,rep,toR_smul]
    rfl

end
end SignReserve
