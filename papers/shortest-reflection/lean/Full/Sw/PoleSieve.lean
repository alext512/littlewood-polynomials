import Sw.PoleSolve

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

theorem top_sieve (hd : d ∈ s) (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (live : 0 < μ d) :
    sieve s μ d (μ d-1) z = deleted d (μ d-1) (fieldP (s.erase d) μ) z := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero z)
  have f := sieve_identity (μ:=μ) hd pd prim (Nat.sub_le _ 1)
  rw [show μ d-(μ d-1)=1 by omega,pow_one] at f
  rw [f,deleted_id pd prim,Nat.sub_add_cancel live]
  exact congrArg cast (mul_prod_erase _ (fun j => phi j^μ j) hd).symm

theorem extract_top (hd : d ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (prim : IsPrimitiveRoot z d) (live : 0 < μ d) (eq : expansion s μ c = u) :
    let b := μ d-1
    let F := fieldP (s.erase d) μ
    aeval jump (deleted d b F z) u 0 =
      z^b * (b.factorial * c d z b) * slope d z ^ μ d * aeval z F := by
  intro b F
  have g : b < μ d := by unfold b; omega
  have e : above (μ d) b = ∅ := by
    ext x
    simp only [above,mem_filter,mem_range,Finset.not_mem_empty,iff_false]
    unfold b
    omega
  rw [←top_sieve hd (pos d hd) prim live,←eq]
  change extract s μ d b z (expansion s μ c) = _
  rw [split_coefficient hd pos prim g,e,sum_empty,add_zero,(diagonal (pos d hd) prim b).2]
  unfold F
  ring

end Poles

end
end Shortest.Frequency
