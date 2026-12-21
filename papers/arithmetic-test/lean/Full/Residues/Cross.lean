import Residues.Assembly
import Residues.Margins

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {J p q : ℕ} {D R : Finset ℕ} {ms : List ℕ}
variable {g : ℕ → ℕ → K} {T : ℤ → K}

theorem against_fixed (h : Ready J D ms) (hp : p ∈ D)
    (keep : Fixed J T) (l : Seq K) {a : ℕ → K} (zero : mean p a = 0) :
    score (chain J ms l) (fun i => T i * table p a i) = 0 := by
  rw [weighted h hp keep,zero,mul_zero]

/-- At the correction's own modulus the mean of a product is retained. -/
theorem diagonal (h : Ready J D ms) (hq : q ∈ D)
    (keep : Fixed J T) (l : Seq K) (a f : ℕ → K) :
    score (chain J ms l) (fun i => T i * table q f i * table q a i) =
      score l T * mean q (fun k => a k * f k) := by
  rw [← weighted h hq keep l (fun k => a k * f k)]
  congr 1
  funext i
  simp only [table]
  ring

/-- At a different modulus the pair factor splits the mean. -/
theorem cross (h : Ready J D ms) (hp : p ∈ D) (hq : q ∈ D)
    (ne : p ≠ q) (keep : Fixed J T) (l : Seq K) {a : ℕ → K}
    (zero : mean p a = 0) (f : ℕ → K) :
    score (chain J ms l) (fun i => T i * table q f i * table p a i) = 0 := by
  have e := paired (h.primes p hp).pos (h.primes q hq).pos (h.step p hp) (h.step q hq)
    ((Nat.coprime_primes (h.primes p hp) (h.primes q hq)).mpr ne) h.positive
    (h.pairs p hp q hq ne) keep l a f
  rw [zero,zero_mul,mul_zero] at e
  conv_lhs =>
    enter [2,i]
    rw [mul_assoc,mul_comm (table q f i)]
  exact e

theorem collapse (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (keep : Fixed J T) (l : Seq K) (f : ℕ → K) :
    (∑ p ∈ R, score (chain J ms l) (fun i => T i * table q f i * table p (g p) i)) =
      if q ∈ R then score l T * mean q (fun k => g q k * f k) else 0 := by
  by_cases ok : q ∈ R
  · rw [if_pos ok, sum_eq_single_of_mem q ok]
    · exact diagonal h hq keep l (g q) f
    · intro p hp ne
      exact cross h (sub hp) hq ne keep l (cen p hp) f
  · rw [if_neg ok]
    apply sum_eq_zero
    intro p hp
    have ne : p ≠ q := fun e => ok (e ▸ hp)
    exact cross h (sub hp) hq ne keep l (cen p hp) f

end
end Residues
