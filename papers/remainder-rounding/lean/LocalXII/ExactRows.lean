import LocalXII.ToneFactor
import LocalXII.HarmonicD
import LocalXII.Smooth

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

theorem projected (p : 0 < s) (D j Z R : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) (i : ℕ) :
    (project (signal s D j Z R g (Q.map rC))).coeff i =
      amplitude s j Z Q i * (kernel s D j Z R g).coeff i := by
  have e : (signal s D j Z R g (Q.map rC)).coeff i =
      ((amplitude s j Z Q i * (kernel s D j Z R g).coeff i : ℝ) : ℂ) := by
    rw [signal,finset_sum_coeff,Complex.ofReal_mul,amplitude_eq p,sum_mul]
    exact sum_congr rfl fun z hz => coefficient_wave (((mem_primitiveRoots p).mp hz).ne_zero p.ne') _ _ _ _ _ _ _ _
  rw [project_coeff,e,Complex.ofReal_re]

theorem exact_rows (p : 0 < s) (D n j : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) (i : ℕ) :
    (smooth s D n j g Q).coeff i =
      amplitude s j (stride n j) Q (i%s) * (kernel s D j (stride n j) (n/2) g).coeff i := by
  rw [smooth,projected p,amp_period]

end Compression

end
end LocalXII
