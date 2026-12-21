import Arithmetic.EndpointBasis

/-! Evaluate one expansion on the initial segment and at zero, isolating
each frequency. The test sequence is real. -/
namespace Arithmetic.Legendre
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {m k b N : ℕ} {s : Finset ℕ} {h : ℕ → ℝ} {c : ↥(nodes s) → ℕ → ℂ}

def isolate (z w : ℂ) : ℂ := if z = w then 1 else 0

def dualVector (x : Index m k → ℂ) : Index m k → ℂ := fun i => conj (x i)

theorem family_expansion (hs : s ⊆ extra m k) (c : ↥(nodes s) → ℕ → ℂ) (b N : ℕ) :
    ∃ x : Index m k → ℂ, ∀ (f : ℂ → ℂ) (u : ℝ), expansion x f u =
      ∑ z : ↥(nodes s), f z * eval (u:ℂ) (rebased (family m k s) c b N z) := by
  let Q := rebased (family m k s) c b N
  have he (z : ↥(nodes s)) : (Q z).degree < ((nodeCap m k (orderOf z.val)+1:ℕ) : WithBot ℕ) := by
    have hh : (Q z).natDegree ≤ nodeCap m k (orderOf z.val) :=
      (rescale_degree _ _).trans (colPoly_degree _)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hh)
  choose X hX using fun z : ↥(nodes s) => single_expansion hs z.property le_rfl (he z)
  refine ⟨∑ z, X z,fun f u => ?_⟩
  rw [expansion_sum]
  exact sum_congr rfl fun z _ => hX z f u

theorem synthesize_dual (x : Index m k → ℂ) (b t : ℕ) :
    synthesize b 1 (dualVector x) t =
      conj (expansion x (fun z => z^t) (Margin.node b t)) := by
  simp only [synthesize,dualVector,expansion,mode,column,_root_.map_sum,_root_.map_mul]
  simp [Margin.node,point]

theorem isolate_sum {s : Finset ℕ} (u : ↥(nodes s) → ℂ) (z : ↥(nodes s)) :
    ∑ i : ↥(nodes s), isolate z i * u i = u z := by
  rw [sum_eq_single z]
  · simp [isolate]
  · intro j _ hj
    have he : z.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [isolate,he]
  · simp

theorem recover_endpoint (hs : Roster m k s) (hb : 0 < b) (hbN : b ≤ N)
    (hu : Margin.Represents N ((family m k s).rows c) h) :
    ∃ x : Index m k → ℂ,
      (∀ j < b, synthesize b 1 (dualVector x) j = (h j:ℂ)) ∧
      (∀ z : ↥(nodes s), expansion x (isolate z) 0 = ((family m k s).rows c z).eval 0) := by
  obtain ⟨x,hx⟩ := family_expansion hs.sub c b N
  refine ⟨x,?_,?_⟩
  · intro t ht
    rw [synthesize_dual,hx]
    have h' := train_represents hu hb t (ht.trans_le hbN)
    exact (congrArg (fun w : ℂ => conj w) h').trans (Complex.conj_ofReal _)
  · intro z
    rw [hx,Complex.ofReal_zero,isolate_sum (fun j => eval 0 (rebased (family m k s) c b N j)) z,rebased_zero]

end
end Arithmetic.Legendre
