import Residues.Transfer

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {J r q : ℕ} {D R : Finset ℕ} {ms : List ℕ}
variable {g : ℕ → ℕ → K} {S : K}

theorem scaled_class (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (v l : Seq K) (hs : S ≠ 0) {a : ℕ} (ha : a < q) :
    (q:K) * S * classSum q a (output J ms R g S v l) =
      S * mass v + if q ∈ R then mass l * g q a else 0 := by
  rw [removed_class h sub cen hq v l S ha]
  have nz : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr (h.primes q hq).ne_zero
  split <;> field_simp <;> ring

/-- All four residue statements on the exact single-and-pair schedule.
The two inputs to the corrected output are arbitrary finite sequences. -/
theorem eq18 (pr : ∀ p ∈ D, Nat.Prime p) (cop : ∀ p ∈ D, J.Coprime p)
    (sub : R ⊆ D) (cen : Centered R g) (hs : S ≠ 0) (v l : Seq K) :
    let ms := schedule D
    let Y := output J ms R g S v l
    (∀ (u : Seq K) p, p ∈ D → ∀ a < p,
      classSum p a (chain J ms u) = mass u / (p:K)) ∧
    (∀ (u : Seq K) p, p ∈ D → ∀ q ∈ D, p ≠ q → ∀ a < p*q,
      classSum (p*q) a (chain J ms u) = mass u / (↑(p*q):K)) ∧
    (∀ r, 0 < r → r ∣ J → ∀ a < r, classSum r a Y = classSum r a v) ∧
    (∀ q ∈ D, ∀ a < q, (q:K) * S * classSum q a Y =
      S * mass v + if q ∈ R then mass l * g q a else 0) := by
  have h := ready pr cop
  exact ⟨fun u _ hp _ ha => at_prime h hp ha u,
    fun u _ hp _ hq ne _ ha => at_product h hp hq ne ha u,
    fun _ hr hd a _ => retained_class h sub cen hr hd v l S a,
    fun _ hq _ ha => scaled_class h sub cen hq v l hs ha⟩

end
end Residues
