import Sw.PoleJointCoeff

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

def termSum (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) (j : ℕ) :=
  ∑ e ∈ s, ∑ w ∈ primitiveRoots e ℂ, w^j*∑ i ∈ range (μ e), c e w i * (j:ℂ)^i

theorem term_eq (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) :
    expansion s μ c = termSum s μ c := by
  funext j
  simp only [termSum,expansion,Finset.sum_apply,mul_sum,Pi.smul_apply,smul_eq_mul,wave]
  exact sum_congr rfl fun e _ => sum_congr rfl fun w _ => sum_congr rfl fun i _ => by ring

theorem paper_20_74 (h : act (fieldP (orders L) μ) u = 0) (whole : Integral u) :
    ∃ c : Family, (∀ j, u j = termSum (orders L) μ c j) ∧
      (∀ d ∈ orders L, ∀ i < μ d, Joint d (fun z => c d z i)) ∧
      (∀ r : Family, (∀ j, u j = termSum (orders L) μ r j) →
        ∀ d ∈ orders L, ∀ z, IsPrimitiveRoot z d → ∀ i < μ d, c d z i = r d z i) := by
  have pos : ∀ i ∈ orders L, 0 < i := fun i hi => (orders_mem.mp hi).1
  obtain ⟨c,eq⟩ := expanded pos h
  refine ⟨c,fun j => congrFun (eq.symm.trans (term_eq ..)) j,fun _ hd _ hi =>
    coefficient pos eq whole hd hi,?_⟩
  intro r er d hd z hz i hi
  exact unique pos (eq.trans ((funext er).trans (term_eq ..).symm)) hd hz hi

theorem same_leading (t : Neighbor.Grid L k q n G a μ)
    (hd : d ∈ orders L) (live : base k q d < μ d)
    (prim : IsPrimitiveRoot z d) (same : act (fieldP (orders L) (base k q)) (a-u) = 0)
    (eq : expansion (orders L) μ c = u) (eq' : expansion (orders L) μ r = a) :
    c d z (μ d-1) = r d z (μ d-1) ∧ c d z (μ d-1) ≠ 0 := by
  obtain ⟨b,hb⟩ := top_matches t hd live prim same eq
  have f := (top_matches t hd live prim (by rw [sub_self,act_nil]) eq').1
  exact ⟨mul_left_cancel₀ (show ((μ d-1:ℕ).factorial:ℂ) ≠ 0 by
    exact_mod_cast Nat.factorial_ne_zero _) (b.symm.trans f),hb⟩

end Poles

end
end Shortest.Frequency
