import Sw.PoleTerms

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

/-- The extension is one-sided. The shift carrying the indices below zero
is unnecessary for the degree and coefficient estimates. -/
structure Expansion (L k q n G : ℕ) (μ : ℕ → ℕ) (a u : Seq ℂ)
    (c r : Family) : Prop where
  grid : Neighbor.Grid L k q n G a μ
  relation : act (fieldP (orders L) (base k q)) (a-u) = 0
  offset : expansion (orders L) μ c = u
  phased : expansion (orders L) μ r = a
  faces : ∀ d ∈ orders L, ∀ i < μ d, Joint d (fun z => c d z i)
  leading_eq : ∀ d ∈ orders L, base k q d < μ d → ∀ z, IsPrimitiveRoot z d →
    let b := μ d-1
    c d z b = r d z b ∧ c d z b ≠ 0 ∧
    leading d b ((orders L).erase d) μ a z = b.factorial*c d z b

theorem prepare (t : Neighbor.Grid L k q n G a μ)
    (same : act (fieldP (orders L) (base k q)) (a-u) = 0)
    (whole : Integral u) :
    ∃ c r, Expansion L k q n G μ a u c r := by
  have pos : ∀ i ∈ orders L, 0 < i := fun i hi => (orders_mem.mp hi).1
  have h := act_kill (field_mono t.tight.1.lower) same
  rw [act_minus,t.tight.1.kills,sub_eq_zero] at h
  obtain ⟨c,eq⟩ := expanded pos h.symm
  obtain ⟨r,eq'⟩ := expanded pos t.tight.1.kills
  refine ⟨c,r,t,same,eq,eq',fun _ hd _ hi => coefficient pos eq whole hd hi,?_⟩
  intro d hd live z hz
  obtain ⟨v,nz⟩ := same_leading t hd live hz same eq eq'
  exact ⟨v,nz,(top_matches t hd live hz same eq).1⟩

end Poles

end
end Shortest.Frequency
