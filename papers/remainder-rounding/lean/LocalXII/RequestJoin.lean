import LocalXII.RequestSchedule

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Requests
open SignReserve Schedule Cost Resources
open scoped Matrix
variable {n d s q w b a i D k u v : ℕ} {e : Entry} {l : Book} {F : DetZ}
  {τ : ℕ → ℕ} {mode : Option ℤ} {L G : ℤ[X]} {x : Data}

open Spec Direct Backend
/-- Each call includes the extension determinants and the complete reserve suite.
The fee argument may count message bits or a specified power-bounded cost. -/
def Exchanges (a : ℕ) (prep : (ℕ → ℕ) → DetZ → ℕ)
    (L G : ℤ[X]) (d w n D : ℕ) (mode : Option ℤ) (x : Data)
    (oracle : ℕ → Vec G) (bound : ℕ) :=
  ∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
  ∀ τ : ℕ → ℕ, (∀ j, τ j ≤ j^a) → ∀ i < n,
    let t := tip G n (x.early + first D x.logs)
    let cut := fun j => update G mode x n D (ask w n i mode j) (oracle (ask w n i mode j))
    call Q F L G d w n i mode t (cut 0) (cut 1) = reply L G d w n D mode x oracle i ∧
    ∃ b, prep τ F + b ≤ bound ∧ window τ Q F L G d w n i mode t (cut 0) (cut 1) b

def tariffDegree (a r c : ℕ) := max r ((max c 1+1)*(7*a+7))+1

theorem combined {oracle : ℕ → Vec G} {r c N : ℕ}
    (prep : (ℕ → ℕ) → DetZ → ℕ)
    (hp : ∀ F, ExactDet F → ∀ τ : ℕ → ℕ, (∀ i, τ i ≤ i^a) → prep τ F ≤ (N+2)^r)
    (bill : Invoice L G d w n D mode x oracle ((N+2)^c)) :
    Exchanges a prep L G d w n D mode x oracle ((N+2)^tariffDegree a r c) := by
  intro Q F cq cf τ h i hi
  obtain ⟨hit,job⟩ := bill Q F cq cf τ a h i hi
  refine ⟨hit,_,?_,job⟩
  have pos : 0 < N+2 := by omega
  have width : (N+2)^c + 2 ≤ (N+2)^(max c 1+1) := by
    refine square_add (Nat.pow_le_pow_right pos (le_max_left _ _)) ?_
    have le : 2 ≤ (N+2)^1 := by rw [pow_one]; omega
    exact le.trans (Nat.pow_le_pow_right pos (le_max_right _ _))
  apply square_add
  · exact (hp F cf τ h).trans (Nat.pow_le_pow_right pos (le_max_left _ _))
  · refine (Nat.pow_le_pow_left width _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (le_max_right _ _)

def signBudget (a n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) (u : ℕ) :=
  let J := Direct.normal L
  let G := greatest J J.natDegree
  let w := Direct.width J.natDegree (1/2)
  let D := max (D₀ k) L.natDegree
  Exchanges a (fun τ F => stages τ F n k mode L) J G J.natDegree w n D mode
    (finalBook G n k D mode) (feedback G n k mode (initialBook n k mode)) u

theorem sign_cost {c : ℕ} (a : ℕ) :
    ∃ p : ℕ, ∀ {n k : ℕ} {L : ℤ[X]} {mode : Option ℤ}, Relation L (k+1) →
      PairLedger n k mode L ((L.natDegree + digits n + 2)^c) →
      signBudget a n k mode L ((L.natDegree + digits n + 2)^p) := by
  obtain ⟨r,h⟩ := two_budget a
  refine ⟨tariffDegree a r c,?_⟩
  intro n k L mode rel ledger
  apply combined _ _ (pair_invoice ledger)
  intro F cf τ b
  exact (h rel ledger cf b).trans (Nat.pow_le_pow_left (by omega) _)

set_option exponentiation.threshold 5000 in
theorem part_e_total (a : ℕ) :
    ∃ c p : ℕ, ∀ {n k : ℕ} {L : ℤ[X]} {mode : Option ℤ},
    0 < k → k < Spec.T n → Relation L (k+1) → RightSign mode k →
    required k L.natDegree n ≤ n →
    Reader.Returns n k mode L ∧ PairLedger n k mode L ((L.natDegree + digits n + 2)^c) ∧
    signBudget a n k mode L ((L.natDegree + digits n + 2)^p) := by
  obtain ⟨c,h⟩ := Reader.partE
  obtain ⟨p,hp⟩ := sign_cost (c:=c) a
  refine ⟨c,p,?_⟩
  intro n k L mode hk cond rel sg long
  obtain ⟨ok,ledger⟩ := h hk cond rel sg long
  exact ⟨ok,ledger,hp rel ledger⟩

end Requests

end
end LocalXII
