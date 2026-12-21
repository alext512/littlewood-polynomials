import Arithmetic.BoxSystem

/-! The exact n-variable remainder system with d = deg(PV) equations.
An arbitrary representative is allowed. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def matrix (n : ℕ) (Q : ℤ[X]) : Fin n → Fin Q.natDegree → ℤ :=
  fun j i => coord Q j i

def rhs (Q H : ℤ[X]) : Fin Q.natDegree → ℤ := fun i => (H %ₘ Q).coeff i

variable {m n k : ℕ} {P Q V G H : ℤ[X]} {a c : ℝ} {w : ℕ → ℝ} {r : Bool}

theorem matrix_apply (hq : Q.Monic) (n i : ℕ) (w : ℕ → ℝ) :
    (wordPoly ℝ n w %ₘ Q.map toReal).coeff i =
      ∑ j : Fin n, w j * ((coord Q j i:ℤ):ℝ) := by
  rw [coeff_mod_word,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by rw [coord_map hq]; rfl

theorem rhs_apply (hq : Q.Monic) (H : ℤ[X]) (i : ℕ) :
    (H.map toReal %ₘ Q.map toReal).coeff i = ((H %ₘ Q).coeff i:ℝ) := by
  rw [← map_modByMonic _ hq,coeff_map]
  rfl

theorem matrix_iff (hq : Q.Monic) :
    Q.map toReal ∣ wordPoly ℝ n w - H.map toReal ↔
      ∀ i, ∑ j : Fin n, w j * (matrix n Q j i:ℝ) = (rhs Q H i:ℝ) := by
  constructor
  · intro h i
    exact (matrix_apply hq _ i w).symm.trans ((congrArg (fun A => A.coeff i)
      (coeff_mod_congr (hq.map toReal) h)).trans (rhs_apply hq H i))
  · intro h
    apply rem_ext (hq.map toReal)
    intro i
    rw [matrix_apply hq,rhs_apply hq]
    exact h ⟨i.val,by simpa only [hq.natDegree_map] using i.isLt⟩

def systems (n : ℕ) (Q H : ℤ[X]) (u : ℚ) :=
  LP.system (matrix n Q) (rhs Q H) u

theorem real_system (hp : P.Monic) (hv : V.Monic) (n : ℕ) (G : ℤ[X]) (u : ℚ) :
    (∃ w : ℕ → ℝ, (∀ j < n, |w j| ≤ (u:ℝ)) ∧ Realizes n P V G w) ↔
      ∃ x : Fin n → ℝ, LP.realizes (matrix n (P*V)) (rhs (P*V) (P*G)) u x := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨fun j => w j,fun j => hw _ j.isLt,(matrix_iff (hp.mul hv)).mp he⟩
  · rintro ⟨x,hx,he⟩
    let w : ℕ → ℝ := fun j => if hj : j < n then x ⟨j,hj⟩ else 0
    refine ⟨w,fun j hj => ?_,(matrix_iff (hp.mul hv)).mpr ?_⟩
    · simpa only [w,dif_pos hj] using hx ⟨j,hj⟩
    · simpa only [w,dif_pos,Fin.isLt,Fin.eta] using he

theorem real_check (hp : P.Monic) (hv : V.Monic) (n : ℕ) (G : ℤ[X]) (u : ℚ) :
    (∃ w : ℕ → ℝ, (∀ j < n, |w j| ≤ (u:ℝ)) ∧ Realizes n P V G w) ↔
      LP.check (systems n (P*V) (P*G) u) = true := by
  rw [real_system hp hv,LP.check_iff ℝ]
  simp only [LP.Solvable,systems,LP.system_iff]

theorem fixed_certificate (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool)
    (G : ℤ[X]) (u : ℚ) :
    Feasible n r P V G (u:ℝ) ↔ Admissible n r P V G ∧
      ∃ x : Fin n → ℚ, (∀ j, |x j| ≤ u) ∧
        ∀ i, ∑ j, x j*(matrix n (P*V) j i:ℚ) = (rhs (P*V) (P*G) i:ℚ) := by
  rw [Feasible,real_system hp hv,LP.certificate]
  simp only [LP.realizes,Rat.cast_id]

def arithmeticCheck (n : ℕ) (r : Bool) (P V G : ℤ[X]) : Bool :=
  decide (ones (ZMod 2) n %ₘ P.map modTwo = 0 ∧
    (G.map modTwo - ones (ZMod 2) n /ₘ P.map modTwo) %ₘ V.map modTwo = 0 ∧
    (r = true → (X^G.natDegree * G - X^(n-1-P.natDegree) * G.reverse) %ₘ V = 0))

theorem arithmetic_check (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) (G : ℤ[X]) :
    Admissible n r P V G ↔ arithmeticCheck n r P V G = true := by
  rw [Admissible,Parity.quotient_iff hp,arithmeticCheck,decide_eq_true_iff,
    modByMonic_eq_zero_iff_dvd (hp.map modTwo),modByMonic_eq_zero_iff_dvd (hv.map modTwo)]
  simp only [ClassMirror,modByMonic_eq_zero_iff_dvd hv,and_assoc]

def testClass (n : ℕ) (r : Bool) (P V G : ℤ[X]) (u : ℚ) :=
  arithmeticCheck n r P V G && LP.check (systems n (P*V) (P*G) u)

theorem testClass_iff (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) (G : ℤ[X]) (u : ℚ) :
    testClass n r P V G u = true ↔ Feasible n r P V G (u:ℝ) := by
  rw [testClass,Bool.and_eq_true,← arithmetic_check hp hv,← real_check hp hv,Feasible]

end
end Arithmetic
