import Sw.PoleRational

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

abbrev specialize (z : ℂ) : ℤ[X] →+* ℂ := (aeval z : ℤ[X] →ₐ[ℤ] ℂ).toRingHom

def polynomialTest (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) : (ℤ[X])[X] :=
  let line := (X - C X : (ℤ[X])[X])
  line ^ i * ((((phi d).map C) /ₘ line)^μ d * (fieldP (s.erase d) μ).map C)

theorem constant_map (z : ℂ) (A : ℤ[X]) :
    (A.map C).map (specialize z) = cast A := by
  rw [Polynomial.map_map]
  have e : (specialize z).comp (C : ℤ →+* ℤ[X]) = Int.castRingHom ℂ := by
    ext x
    simp [specialize]
  rw [e]

theorem specialize_test (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) (z : ℂ) :
    (polynomialTest s μ d i).map (specialize z) = sieve s μ d i z := by
  simp only [polynomialTest,sieve,removed,Polynomial.map_mul,Polynomial.map_pow,
    map_divByMonic _ (monic_X_sub_C _),constant_map,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C]
  have e : specialize z X = z := aeval_X z
  rw [e]

def Probe (P : (ℤ[X])[X]) (v : ℕ → ℤ[X]) :=
  ∑ i ∈ range (P.natDegree+1), P.coeff i * v i

theorem probe_at (z : ℂ) (P : (ℤ[X])[X]) (v : ℕ → ℤ[X]) :
    aeval jump (P.map (specialize z)) (fun j => aeval z (v j)) 0 = aeval z (Probe P v) := by
  rw [signal_range _ _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),Probe,map_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_map,map_mul]; rfl

end Poles

end
end Shortest.Frequency
