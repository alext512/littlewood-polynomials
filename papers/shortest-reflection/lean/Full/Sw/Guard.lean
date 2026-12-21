import Sw.Special

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d L k p j q n G t b w : ℕ} {μ : ℕ → ℕ} {B H M : ℝ}

theorem stride_lower (hd : d ∈ orders L) (lb : b ≤ L) (pd : t*d = w)
    (pt : 0 < t) (u : t ≤ b) (pB : 0 ≤ B)
    (near : B + lg (12*w) ≤ lg n) (far : B ≤ 2*(lg n - (3+2*lg L))) :
    (t:ℝ)*B ≤ (b:ℝ)*(lg n-lg (6*max 1 b*d)) := by
  by_cases z : 2*t ≤ b
  · have g := stride_cost hd lb
    have r : 2*(t:ℝ) ≤ b := by exact_mod_cast z
    calc
      _ ≤ t*(2*(lg n-lg (6*max 1 b*d))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 2*t*(lg n-lg (6*max 1 b*d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right r (by linarith)
  · have x : 6*max 1 b*d ≤ 12*w := by
      rw [← pd,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have g := lg_le x
    exact mul_le_mul (by exact_mod_cast u) (by linarith) pB (Nat.cast_nonneg _)

theorem guard (r : Restriction L k q n G μ) (hd : d ∈ band L)
    (pd : t*d = w) (pt : 0 < t) (pB : 0 ≤ B)
    (near : B + lg (12*w) ≤ lg n) (far : B ≤ 2*(lg n - (3+2*lg L)))
    (start : H+2*lg L ≤ G) (cost : below μ d + above μ L d < H + (t:ℝ)*B) : μ d ≤ t := by
  by_contra! h
  obtain ⟨l,u⟩ := mem_band.mp hd
  have hd' := orders_mem.mpr (show 0 < d ∧ d ≤ L by omega)
  have ex : base k q d < μ d := by rw [base,if_neg l.ne']; split <;> omega
  have m := round_bill r hd' ex
  have g := stride_lower hd' ((Nat.sub_le (μ d) 1).trans (r.upper _ hd')) pd pt
    (by omega) pB near far
  dsimp only at m
  linarith [lg_le u]

theorem outside (a : Cap L k M μ) (pm : 0 ≤ M) (r : Restriction L k q n G μ)
    (hd : d ∈ band L) (hp : Nat.Prime p) (eq : d = p^(j+1))
    (cost : ((k:ℝ)+2*M*lg L)*lg p < (G + lg n - 3 - 4*lg L)*d.totient)
    (b : 0 ≤ lg n-(3+2*lg L)) : μ d ≤ 1 := by
  by_contra! h
  obtain ⟨l,u⟩ := mem_band.mp hd
  have hd' := orders_mem.mpr (show 0 < d ∧ d ≤ L by omega)
  have ex : base k q d < μ d := by rw [base,if_neg l.ne']; split <;> omega
  have m := round_bill r hd' ex
  have g := stride_cost hd' ((Nat.sub_le (μ d) 1).trans (r.upper _ hd'))
  have j' : (1:ℝ) ≤ ((μ d-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ μ d-1 by omega)
  have w := mul_le_mul j' (sub_le_sub_left g (lg n)) b (Nat.cast_nonneg _)
  have pt := Nat.totient_pos.mpr (Nat.zero_lt_of_lt l)
  have z := (outer_bill a pm hd hp eq).trans_lt ((div_lt_iff₀ (by positivity)).mpr cost)
  dsimp only at m
  linarith [lg_le u]

end
end Shortest.Frequency
