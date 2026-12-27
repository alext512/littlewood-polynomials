import F167.Small
import F167.Excess
import F167.Rates

/-! The integer lower bound and finite difference argument give the log price at the chosen order. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m f : ℕ → ℕ} {n D s j : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ}

/-- An integral product over the primitive conjugates detects the excess.
The full multiplicity in sideNorm is the exponent on the derivative. -/
theorem geometric (hc : Chain D m f g) (hs : s ∈ Icc 1 D) (hu : m s < f s)
    (hb : D^4+(f s-1)*j < n)
    (hr : Recurs n ((layers D m).map toC) ((fun i => (u i:ℂ))-intSeq g))
    (ht : ∀ i < n, |u i| ≤ tol m n D) :
    ((j:ℝ)^(f s-1))^s.totient ≤
      sideNorm D s f * (2^(f s-1) * tol m n D)^s.totient := by
  refine (le_mul_of_one_le_right (by positivity) (hc.lower hs hu)).trans ?_
  rw [← Complex.card_primitiveRoots,sideNorm,← prod_const,← prod_const,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro z hz
  exact hc.diff_bound hs hu ((mem_primitiveRoots (mem_Icc.mp hs).1).mp hz) hb hr fun i hi => by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using ht i hi

namespace Guard
variable (h : Guard m n D)
include h

theorem side_lower (hc : Chain D m f g) (hs : s ∈ Icc 1 D) (hu : m s < f s)
    (hr : Recurs n ((layers D m).map toC) ((fun i => (u i:ℂ))-intSeq g))
    (ht : ∀ i < n, |u i| ≤ tol m n D) :
    0 ≤ Real.log (sideNorm D s f) + s.totient *
      (Real.log (ratePow n (f s-1)) + Real.log (tol m n D)) := by
  let j := f s-1
  let b := stride n j
  have hj : j ≤ D := (Nat.sub_le _ _).trans (hc.le _ hs)
  have hb : (0:ℝ) < b := by exact_mod_cast h.stride_pos hj
  have hp := h.tol_pos
  have he := geometric hc hs hu (h.stride_room j) hr ht
  change ((b:ℝ)^j)^s.totient ≤ sideNorm D s f * (2^j * tol m n D)^s.totient at he
  have hw := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow,Real.log_mul (hc.side_pos hs).ne' (by positivity),
    Real.log_pow,Real.log_mul (by positivity) hp.ne',Real.log_pow] at hw
  have hh : (2/(b:ℝ))^j ≤ ratePow n j := pow_le_pow_left₀ (by positivity) (h.rate hj) _
  have hx := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_div (by norm_num) hb.ne'] at hx
  change 0 ≤ Real.log (sideNorm D s f) + s.totient *
      (Real.log (ratePow n j) + Real.log (tol m n D))
  linarith only [hw,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s.totient)]

theorem log_cost (hs : s ∈ Icc 1 D) :
    Real.log (priceAt m n D s) = (m s + (1:ℝ)) * Real.log s +
      Real.log (ratePow n (m s)) + Real.log (cross m D s) := by
  have hp := rate_pos h.np (m s)
  have hv := cross_pos m D s
  have hh : 0 < s := (mem_Icc.mp hs).1
  change Real.log ((s:ℝ)^(m s+1) * ratePow n (m s) * cross m D s) = _
  rw [Real.log_mul (by positivity) hv.ne',Real.log_mul (by positivity) hp.ne',
    Real.log_pow,Nat.cast_add,Nat.cast_one]

theorem cost_negative (hs : s ∈ Icc 1 D) :
    Real.log (tol m n D) + Real.log (priceAt m n D s) + 5 * Real.log D < 0 := by
  have hd := h.dp
  have ht := h.tol_pos
  have hp : 0 < priceAt m n D s := by
    have := rate_pos h.np (m s)
    have := cross_pos m D s
    have hh : 0 < s := (mem_Icc.mp hs).1
    change 0 < (s:ℝ)^(m s+1) * ratePow n (m s) * cross m D s
    positivity
  have hu : tol m n D * priceAt m n D s * (D:ℝ)^5 < 1 :=
    lt_of_le_of_lt (by gcongr; exact le_amp hs m n) h.absorbed
  have hx := Real.log_neg (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul ht.ne' hp.ne',
    Real.log_pow,Nat.cast_ofNat] at hx
  exact hx

end Guard

end
end F167
