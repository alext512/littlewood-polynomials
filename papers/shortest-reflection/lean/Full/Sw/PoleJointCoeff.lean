import Sw.PoleSpecialize

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem probe_formula {f : ℂ → Seq ℂ}
    (h : ∃ v : ℕ → ℤ[X], ∀ z j, f z j = aeval z (v j))
    (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) :
    Joint d (fun z => extract s μ d i z (f z)) := by
  obtain ⟨v,hv⟩ := h
  refine .poly ⟨Probe (polynomialTest s μ d i) v,fun z => ?_⟩
  have e : f z = fun j => aeval z (v j) := funext (hv z)
  rw [←probe_at,specialize_test,e,extract]

theorem probe_int (h : Integral u) (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) :
    Joint d (fun z => extract s μ d i z u) := by
  choose v hv using h
  apply probe_formula (f:=fun _ => u)
  exact ⟨fun j => C (v j),fun z j => by rw [hv,aeval_C]; simp⟩

theorem probe_response (s : Finset ℕ) (μ : ℕ → ℕ) (d i j : ℕ) :
    Joint d (response s μ d i j) := by
  apply probe_formula (f:=fun z => wave z j)
  refine ⟨fun a => C ((a:ℤ)^j)*X^a, fun z a => ?_⟩
  dsimp only
  simp [wave]

theorem coefficient {c : Family} (pos : ∀ i ∈ s, 0 < i)
    (eq : expansion s μ c = u) (whole : Integral u) (hd : d ∈ s) (hi : i < μ d) :
    Joint d (fun z => c d z i) := by
  generalize he : μ d-i = l
  induction l using Nat.strong_induction_on generalizing i with
  | h l ih =>
    have g : Joint d (fun z => ∑ j ∈ above (μ d) i, c d z j * response s μ d i j z) := by
      refine Joint.sum (fun j z => c d z j*response s μ d i j z) _ (fun j hj => ?_)
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have j' := mem_range.mp a
      exact (ih (μ d-j) (by omega) j' rfl).mul (probe_response s μ d i j)
    have den := (probe_response s μ d i i).inv (fun _ hz => diagonal_ne hd pos hz i)
    apply (((probe_int whole s μ d i).add g.neg).mul den).agree
    intro z hz
    rw [solved hd pos hz hi eq,div_eq_mul_inv,sub_eq_add_neg]

end Poles

end
end Shortest.Frequency
