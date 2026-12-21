import Residues.Setup
import Residues.Joint

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] {J p q a b m : ℕ} {D : Finset ℕ} {ms : List ℕ}

/-- The sum over one entire residue class, both positive and negative sites. -/
def classSum (m a : ℕ) (u : Seq K) : K :=
  ∑ i ∈ u.support with res m i = a, u i

def cell (a i : ℕ) : K := if i = a then 1 else 0

theorem as_score (m a : ℕ) (u : Seq K) :
    classSum m a u = score u (table m (cell a)) := by
  simp only [classSum,sum_filter,score_eq,table,cell,mul_ite,mul_one,mul_zero]

theorem cell_mean (ha : a < m) : mean m (cell a : ℕ → K) = 1/(m:K) := by
  simp [mean,cell,ha]

theorem mean_times_cell (ha : a < m) (g : ℕ → K) :
    mean m (fun i => g i * cell a i) = g a / (m:K) := by
  simp [mean,cell,ha]

theorem fixed_one (J : ℕ) : Fixed J (fun _ => (1:K)) := fun _ _ => rfl

variable [CharZero K]

theorem weighted (h : Ready J D ms) (hp : p ∈ D)
    {T : ℤ → K} (keep : Fixed J T) (u : Seq K) (g : ℕ → K) :
    score (chain J ms u) (fun i => T i * table p g i) = score u T * mean p g :=
  single (h.primes p hp).pos (h.step p hp) h.positive (h.singles p hp) keep u g

theorem uniform (hm : 0 < m) (cop : J.Coprime m) (pos : Positive ms)
    (mem : m ∈ ms) (ha : a < m) (u : Seq K) :
    classSum m a (chain J ms u) = mass u / (m:K) := by
  rw [as_score]
  simpa only [one_mul,cell_mean ha,mass,mul_one_div] using
    single hm cop pos mem (fixed_one J) u (cell a)

theorem at_prime (h : Ready J D ms) (hp : p ∈ D) (ha : a < p) (u : Seq K) :
    classSum p a (chain J ms u) = mass u / (p:K) :=
  uniform (h.primes p hp).pos (h.step p hp) h.positive (h.singles p hp) ha u

theorem at_product (h : Ready J D ms) (hp : p ∈ D) (hq : q ∈ D)
    (ne : p ≠ q) (ha : a < p*q) (u : Seq K) :
    classSum (p*q) a (chain J ms u) = mass u / (↑(p*q):K) :=
  uniform (Nat.mul_pos (h.primes p hp).pos (h.primes q hq).pos)
    (Nat.coprime_mul_iff_right.mpr ⟨h.step p hp,h.step q hq⟩) h.positive
    (h.pairs p hp q hq ne) ha u

theorem joint_cells (h : Ready J D ms) (hp : p ∈ D) (hq : q ∈ D)
    (ne : p ≠ q) (ha : a < p) (hb : b < q) (u : Seq K) :
    (∑ i ∈ (chain J ms u).support with res p i = a ∧ res q i = b, chain J ms u i)
      = mass u / ((p:K)*q) := by
  have t := paired (h.primes p hp).pos (h.primes q hq).pos (h.step p hp) (h.step q hq)
    ((Nat.coprime_primes (h.primes p hp) (h.primes q hq)).mpr ne) h.positive
    (h.pairs p hp q hq ne) (fixed_one J) u (cell a) (cell b)
  rw [cell_mean ha,cell_mean hb,div_mul_div_comm,one_mul,mul_one_div] at t
  rw [mass,← t,sum_filter,score_eq]
  apply sum_congr rfl
  intro i _
  by_cases u₁ : res p i = a <;> by_cases u₂ : res q i = b <;> simp [table,cell,u₁,u₂]

end
end Residues
