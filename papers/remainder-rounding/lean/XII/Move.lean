import XII.Derivative
import Arithmetic.Round

/-! An actual integral multiplier, a free second correction, and both conjugate bounds. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {Q s t D r j d c : ℕ} {H G V U : ℤ[X]} {z : ℂ} {m : ℕ → ℕ}

theorem even_round (hd : 0 < d) (h : ScalarIn (cyclotomic d ℤ) G c)
    (hc : 0 < c) (H : ℤ[X]) :
    ∃ B : ℤ[X], ∀ z : ℂ, IsPrimitiveRoot z d →
      ‖aeval z (H+2*G*B)‖ ≤ 4*(c:ℝ)*d := by
  obtain ⟨R,_,hr⟩ := round_step hd h hc (-(H.map toReal))
  refine ⟨2*R,fun z hz => ?_⟩
  have he := hr z hz
  rw [sub_neg_eq_add,← Polynomial.map_add,rC_toReal,eval_toC] at he
  rwa [show H+2*G*(2*R) = 4*G*R+H by ring]

def billJet (D : ℕ) (m : ℕ → ℕ) (Q r : ℕ) := Q^(r+1)*key m D Q

def firstBill (D : ℕ) (m : ℕ → ℕ) (Q r : ℕ) : ℝ :=
  derivativeCap Q ^ r * ((key m D Q:ℝ)*(2^Q)^Q)

def nextBill (D : ℕ) (m : ℕ → ℕ) (Q r : ℕ) : ℝ :=
  4*(billJet D m Q r:ℝ)*Q

def alter (D : ℕ) (m : ℕ → ℕ) (Q r : ℕ) (V U : ℤ[X]) :=
  cyclotomic Q ℤ^r * coRows D m Q * V + cyclotomic Q ℤ^(r+1) * coRows D m Q * U

structure Moved (D : ℕ) (m : ℕ → ℕ) (Q r : ℕ) (V U : ℤ[X]) : Prop where
  unit : UnitAt Q V
  change : ∀ z : ℂ, IsPrimitiveRoot z Q →
    aeval z (hasseDeriv r (alter D m Q r V U)) ≠ 0
  first : ∀ z : ℂ, IsPrimitiveRoot z Q →
    ‖aeval z (hasseDeriv r (alter D m Q r V U))‖ ≤ firstBill D m Q r
  next : ∀ z : ℂ, IsPrimitiveRoot z Q →
    ‖aeval z (hasseDeriv (r+1) (alter D m Q r V U))‖ ≤ nextBill D m Q r

theorem move_at (hq : IsPrimePow Q) (hd : Q ∈ Icc 1 D) (m : ℕ → ℕ) (r : ℕ) :
    ∃ V U, Moved D m Q r V U := by
  obtain ⟨V,hV,hv⟩ := unit_product hq hd m
  let G := derivative (cyclotomic Q ℤ)^(r+1)*coRows D m Q
  let H := hasseDeriv (r+1) (cyclotomic Q ℤ ^ r * coRows D m Q * V)
  have he : ScalarIn (cyclotomic Q ℤ) G (billJet D m Q r) :=
    ((derivative_scalar hq.pos).pow _).mul (co_scalar hd m)
  have hu : 0 < billJet D m Q r := Nat.mul_pos (pow_pos hq.pos _) (key_pos _ _ _)
  obtain ⟨B,hB⟩ := even_round hq.pos he hu H
  have hf (z : ℂ) (hz : IsPrimitiveRoot z Q) :
      aeval z (hasseDeriv r (alter D m Q r V (2*B))) =
        aeval z (derivative (cyclotomic Q ℤ)) ^ r * aeval z (coRows D m Q * V) := by
    rw [alter,map_add,_root_.map_add,
      jet_zero hq.pos hz (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (Nat.lt_succ_self _),
      add_zero,mul_assoc,top_jet hq.pos hz]
  refine ⟨V,2*B,hV,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [hf z hz,_root_.map_mul]
    exact mul_ne_zero (pow_ne_zero _ (derivative_ne hq.pos hz))
      (mul_ne_zero (coRows_ne hd hz m) (hV.nonzero hq.pos hz))
  · rw [hf z hz,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (derivative_le hq.pos hz) _)
      (hv z hz) (norm_nonneg _) (pow_nonneg (zero_le_one.trans (derivativeCap_ge _)) _)
  have hh := hB z hz
  rw [alter,map_add,_root_.map_add,mul_assoc (cyclotomic Q ℤ^(r+1)),top_jet hq.pos hz]
  rw [_root_.map_add] at hh
  convert hh using 2
  dsimp only [G,H]
  simp only [_root_.map_mul,_root_.map_pow,_root_.map_ofNat]
  ring

end
end XII
