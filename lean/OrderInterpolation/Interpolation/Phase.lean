import Interpolation.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! Pairing over the entire coefficient support, including terms
beyond the interval where the bias is given. -/

variable {R : Type*} [CommRing R]

def pair (g : ℕ → R) : ℤ[X] →+ R where
  toFun P := P.sum fun j a => (a:R) * g j
  map_zero' := sum_zero_index _
  map_add' P Q := sum_add_index P Q _ (by simp) (by intros;rw [Int.cast_add,add_mul])

theorem support_pair (g : ℕ → R) (P : ℤ[X]) :
    pair g P = ∑ j ∈ P.support, (P.coeff j:R) * g j := rfl

theorem mono_pair (g : ℕ → R) (n : ℕ) (a : ℤ) :
    pair g (monomial n a) = (a:R) * g n :=
  sum_monomial_index a (fun j b => (b:R) * g j) (by simp)

theorem one_pair (g : ℕ → R) (n : ℕ) : pair g (X^n) = g n := by
  simpa only [← C_mul_X_pow_eq_monomial,C_1,one_mul,Int.cast_one] using mono_pair g n 1

theorem pair_J (g : ℕ → R) (n : ℕ) : pair g (J n) = ∑ j ∈ range n, g j := by
  simp only [J,map_sum,one_pair]

theorem pair_add (f g : ℕ → R) (P) : pair (fun j => f j + g j) P = pair f P + pair g P := by
  simp only [support_pair,mul_add,sum_add_distrib]

theorem pair_sub (f g : ℕ → R) (P) : pair (fun j => f j - g j) P = pair f P - pair g P := by
  simp only [support_pair,mul_sub,sum_sub_distrib]

theorem pair_scale (a : R) (g : ℕ → R) (P) :
    pair (fun j => a * g j) P = a * pair g P := by
  rw [support_pair,support_pair,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_cast (g : ℕ → ℤ) (P) : pair (fun j => (g j:R)) P = (pair g P : R) := by
  simp [support_pair]

theorem integral_pair {H : ℤ[X]} {n : ℕ} (par : (2 : ℤ[X]) ∣ H - J n) (g : ℕ → ℤ) :
    ∃ b : ℤ, pair g H - ∑ j ∈ range n, g j = 2*b := by
  obtain ⟨V,hV⟩ := par
  refine ⟨pair g V,?_⟩
  rw [← pair_J,← map_sub,hV,two_mul,map_add,two_mul]

/-- Biases live on a prefix. A pairing equation holds at all indices
on the polynomial side. -/
def Matches (n : ℕ) (w : ℕ → R) (H : ℤ[X]) (u : ℕ → R) : Prop :=
  ∑ j ∈ range n, w j * u j = pair u H

def Phase (n : ℕ) (w u : ℕ → ℝ) (g : ℕ → ℤ) : Prop :=
  ∃ b : ℤ, (∑ j ∈ range n, w j * u j) - ↑(∑ j ∈ range n, g j) = 2*(b:ℝ)

theorem phase {n : ℕ} {w u P : ℕ → ℝ} {H : ℤ[X]} {g : ℕ → ℤ}
    (par : (2 : ℤ[X]) ∣ H-J n) (mat : Matches n w H u)
    (extended : ∀ j, u j = P j + g j) (zero : pair P H = 0) : Phase n w u g := by
  obtain ⟨b,hb⟩ := integral_pair par g
  refine ⟨b,?_⟩
  rw [mat,show u = fun j => P j+(g j:ℝ) from funext extended,
    pair_add,zero,zero_add,pair_cast]
  exact_mod_cast hb

end

end Interpolation
