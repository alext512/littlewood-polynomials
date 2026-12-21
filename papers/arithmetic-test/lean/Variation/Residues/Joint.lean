import Residues.Order
import Residues.Permute

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] {J p q : ℕ} {ms : List ℕ} {T : ℤ → K}

def mean (p : ℕ) (g : ℕ → K) := (∑ a ∈ range p, g a) / (p:K)

def table (p : ℕ) (g : ℕ → K) : ℤ → K := fun i => g (res p i)

theorem pull_single (hp : 0 < p) (cop : J.Coprime p)
    (h : Fixed J T) (g : ℕ → K) :
    pull J p (fun i => T i * table p g i) = fun i => T i * mean p g := by
  funext x
  simp only [pull,h x,table,← mul_sum,mean,single_sum hp cop,mul_div_assoc]

/-- Joint uniformity for arbitrary tests on the two residues. -/
theorem pull_joint (hp : 0 < p) (hq : 0 < q)
    (jp : J.Coprime p) (jq : J.Coprime q) (pq : p.Coprime q)
    (h : Fixed J T) (g : ℕ → ℕ → K) :
    pull J (p*q) (fun i => T i * g (res p i) (res q i)) =
      fun i => T i * ((∑ a ∈ range p, ∑ b ∈ range q, g a b)/((p:K)*q)) := by
  funext x
  simp only [pull,h x,← mul_sum,product_sum hp hq jp jq pq,Nat.cast_mul,mul_div_assoc]

variable [CharZero K]

theorem single (hp : 0 < p) (cop : J.Coprime p) (pos : Positive ms)
    (m : p ∈ ms) (h : Fixed J T) (u : Seq K) (g : ℕ → K) :
    score (chain J ms u) (fun i => T i * table p g i) = score u T * mean p g := by
  rw [extract m pos (pull_single hp cop h g) (fixed_scale h _) u,score_scale]

theorem joint (hp : 0 < p) (hq : 0 < q) (jp : J.Coprime p) (jq : J.Coprime q)
    (pq : p.Coprime q) (pos : Positive ms) (m : p*q ∈ ms)
    (h : Fixed J T) (u : Seq K) (g : ℕ → ℕ → K) :
    score (chain J ms u) (fun i => T i * g (res p i) (res q i)) =
      score u T * ((∑ a ∈ range p, ∑ b ∈ range q, g a b)/((p:K)*q)) := by
  rw [extract m pos (pull_joint hp hq jp jq pq h g) (fixed_scale h _) u,score_scale]

theorem paired (hp : 0 < p) (hq : 0 < q) (jp : J.Coprime p) (jq : J.Coprime q)
    (pq : p.Coprime q) (pos : Positive ms) (m : p*q ∈ ms)
    (h : Fixed J T) (u : Seq K) (g f : ℕ → K) :
    score (chain J ms u) (fun i => T i * (table p g i * table q f i)) =
      score u T * (mean p g * mean q f) := by
  have e := joint hp hq jp jq pq pos m h u (fun a b => g a * f b)
  simp only [table]
  rw [e]
  simp only [← mul_sum,← sum_mul,mean]
  ring

end
end Residues
