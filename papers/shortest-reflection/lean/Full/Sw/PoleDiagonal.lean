import Sw.PoleScreen

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

def extract (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) (z : ℂ) (u : Seq ℂ) :=
  aeval jump (sieve s μ d i z) u 0

def response (s : Finset ℕ) (μ : ℕ → ℕ) (d i j : ℕ) (z : ℂ) :=
  extract s μ d i z (wave z j)

theorem diagonal (hd : 0 < d) (prim : IsPrimitiveRoot z d) (i : ℕ) :
    (∀ j < i, response s μ d i j z = 0) ∧
    response s μ d i i z = i.factorial * z^i *
        (slope d z ^ μ d * aeval z (fieldP (s.erase d) μ)) := by
  let R := removed d z ^ μ d * cast (fieldP (s.erase d) μ)
  have f := paper_9 (P:=X-C z) (z:=z) (by simp) i R
  simp only [response,extract,sieve,←raw_signal]
  refine ⟨f.1,f.2.trans ?_⟩
  unfold R
  rw [derivative_X_sub_C,eval_one,mul_one,eval_mul,eval_pow,
      derivative_at hd prim,at_cast]

theorem diagonal_ne (hd : d ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (prim : IsPrimitiveRoot z d) (i : ℕ) :
    response s μ d i i z ≠ 0 := by
  have pd := pos d hd
  rw [(diagonal pd prim i).2]
  have hs : ∀ e ∈ s.erase d, 0 < e ∧ e ≠ d :=
    fun e he => ⟨pos e (mem_erase.mp he).2,(mem_erase.mp he).1⟩
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero i)
    (pow_ne_zero i (prim.ne_zero pd.ne'))) (mul_ne_zero (pow_ne_zero _ (slope_live pd prim))
    (outside pd prim hs μ))

end Poles

end
end Shortest.Frequency
