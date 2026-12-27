import LocalXII.IntegersD

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

def shadow (s j : ℕ) (Q : ℝ[X]) :=
  (hasseDeriv j Q) %ₘ cyclotomic s ℝ

def amplitude (s j Z : ℕ) (Q : ℝ[X]) (a : ℕ) :=
  traces s (j+(s-a%s)) (shadow s j Q) / (Z:ℝ)^j

theorem amp_period (s j Z : ℕ) (Q : ℝ[X]) (i : ℕ) :
    amplitude s j Z Q (i%s) = amplitude s j Z Q i := by
  simp [amplitude]

theorem inverse (p : 0 < s) (h : IsPrimitiveRoot z s) (i : ℕ) :
    z^(s-i%s) = (z⁻¹)^i := by
  have inv : z^(i%s) = z^i := by
    have e := congrArg (fun n => z^n) (Nat.mod_add_div i s)
    simpa [pow_add,pow_mul,h.pow_eq_one] using e
  rw [inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero i (h.ne_zero p.ne'))
  rw [inv_mul_cancel₀ (pow_ne_zero i (h.ne_zero p.ne'))]
  rw [← inv,← pow_add,Nat.sub_add_cancel (Nat.mod_lt i p).le,h.pow_eq_one]

theorem amplitude_eq (p : 0 < s) (j Z : ℕ) (Q : ℝ[X]) (i : ℕ) :
    (amplitude s j Z Q i:ℂ) =
      ∑ z ∈ primitiveRoots s ℂ, jet z j (Q.map rC) * (z/Z)^j * (z⁻¹)^i := by
  rw [amplitude,shadow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    traces_eq p _ _ (rem_degree p _),sum_div]
  refine sum_congr rfl fun z hz => ?_
  have h := (mem_primitiveRoots p).mp hz
  rw [eval_rem rC _ p h,jet,hasse_map,pow_add,inverse p h,div_pow]
  ring

theorem amplitude_const (p : 0 < s) (j Z : ℕ) (A B : ℝ[X])
    (same : ∀ z, IsPrimitiveRoot z s → jet z j (A.map rC) = jet z j (B.map rC)) :
    amplitude s j Z A = amplitude s j Z B := by
  funext i
  apply Complex.ofReal_injective
  rw [amplitude_eq p,amplitude_eq p]
  exact sum_congr rfl fun z hz => by rw [same z ((mem_primitiveRoots p).mp hz)]

end Compression

end
end LocalXII
