import Residues.Plan
import Residues.Order

open Finset
namespace Residues

structure Ready (J : ℕ) (D : Finset ℕ) (ms : List ℕ) : Prop where
  positive : Positive ms
  primes : ∀ p ∈ D, Nat.Prime p
  step : ∀ p ∈ D, J.Coprime p
  singles : ∀ p ∈ D, p ∈ ms
  pairs : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → p*q ∈ ms

variable {J : ℕ} {D : Finset ℕ}

theorem ready (pr : ∀ p ∈ D, Nat.Prime p) (cop : ∀ p ∈ D, J.Coprime p) :
    Ready J D (schedule D) := by
  refine ⟨?_,pr,cop,fun _ => single_factor,fun _ a _ b => pair_factor a b⟩
  intro n hn
  rcases mem_schedule.mp hn with mem|⟨p,hp,q,hq,_,rfl⟩
  · exact (pr n mem).pos
  · exact Nat.mul_pos (pr p hp).pos (pr q hq).pos

theorem ready_of_missing (pr : ∀ p ∈ D, Nat.Prime p) (missing : ∀ p ∈ D, ¬p ∣ J) :
    Ready J D (schedule D) :=
  ready pr fun p h => ((pr p h).coprime_iff_not_dvd.mpr (missing p h)).symm

end Residues
