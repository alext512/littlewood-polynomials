import Sw.Mean
import Sw.OddNorm
import Sw.Parseval

namespace Shortest.Edge
open Polynomial Finset Reflection
noncomputable section

variable {p n k : ℕ} {u : Word}

theorem upper (hp : Nat.Prime p) (s : Signs n u) :
    ((p-1:ℕ):ℝ)^(p-1) * ‖value p (poly n u)‖^2 ≤ (((n:ℝ)+p)^2)^(p-1) := by
  obtain ⟨z,hz⟩ := root hp
  let f := fun a : ℕ => ‖aeval (z^a) (poly n u)‖^2
  have pos : 0 < (nz p).card := by rw [count hp]; have := hp.one_lt; omega
  have h := agm f pos (fun _ _ => sq_nonneg _)
  rw [count hp] at h
  have hpv : ∏ i ∈ nz p, f i = ‖value p (poly n u)‖^2 := by
    rw [value,←reindex hp hz (fun z => aeval z (poly n u)),Complex.norm_prod,←prod_pow]
  rw [hpv] at h
  have cap : ∑ i ∈ nz p, f i ≤ ((n:ℝ)+p)^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _))
      (parseval hp hz s)
  exact h.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) cap _)

/-- A prime that fails to divide a competing length must obey the
integer version of the Parseval bound. -/
theorem obstruction (hp : Nat.Prime p) (s : Signs n u) (o : Vanishes n k u)
    (hn : ¬ p ∣ n) : (p-1)^(p-1)*(p^k)^2 ≤ ((n+p)^2)^(p-1) := by
  have h := lower hp hn s o
  have prod := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (show 0 ≤ ((p-1:ℕ):ℝ)^(p-1) by positivity)
  have e := prod.trans (upper hp s)
  exact_mod_cast e

end
end Shortest.Edge
