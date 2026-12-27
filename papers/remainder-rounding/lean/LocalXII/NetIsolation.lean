import LocalXII.NetCancel

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
variable {S : Finset ℂ} {P : ℂ → ℂ[X]} {z : ℂ} {H F : ℝ}
structure Turn (S : Finset ℂ) (d m : ℕ) : Prop where
  size : S.card ≤ d
  unit : ∀ z ∈ S, ‖z‖ = 1
  different : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → ShortTurn (d^2) (w^m/z^m)

def fixed (S : Finset ℂ) (c : ℂ → ℂ) (j : ℕ) := ∑ w ∈ S, c w * w^j

theorem Turn.extract (h : Turn S d m) (hz : z ∈ S) {c : ℂ → ℂ}
    (cap : ∀ j ≤ d^3, ‖fixed S c ((a+j)*m)‖ ≤ x) : ‖c z‖ ≤ x := by
  have nz : z ≠ 0 := by
    intro e
    simpa [e] using h.unit _ hz
  let χ := fun w : ℂ => w^m/z^m
  let w := fun u : ℂ => c u * (u^m)^a
  have diff : ∀ u ∈ S.erase z, ShortTurn (d^2) (χ u) :=
    fun u hu => h.different z hz u (mem_erase.mp hu).2 (mem_erase.mp hu).1
  have f (j : ℕ) : fixed S c ((a+j)*m) / ((z^m)^j) =
      w z + ∑ u ∈ S.erase z, w u * χ u ^ j := by
    have d (u : ℂ) : c u * u^((a+j)*m) / ((z^m)^j) = w u * χ u^j := by
      unfold χ w
      rw [mul_comm (a+j),pow_mul,pow_add,div_pow,mul_assoc,mul_div_assoc,mul_div_assoc]
    rw [fixed,Finset.sum_div]
    simp only [d]
    rw [← add_sum_erase _ _ hz,show χ z = 1 from div_self (pow_ne_zero _ nz),one_pow,mul_one]
  have sub : d^2 * (S.erase z).card ≤ d^3 := by
    rw [show 3=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans h.size)
  have pick : ‖w z‖ ≤ x := by
    refine isolate (w:=w) diff ?_
    intro j hj
    rw [← f,norm_div,norm_pow,norm_pow,h.unit _ hz,one_pow,one_pow,div_one]
    exact cap j (hj.trans sub)
  simpa only [w,norm_mul,norm_pow,h.unit _ hz,one_pow,mul_one] using pick

end Sampling

end
end LocalXII
