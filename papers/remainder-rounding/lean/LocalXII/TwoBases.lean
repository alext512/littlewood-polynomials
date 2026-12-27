import LocalXII.BinaryBudget
import Arithmetic.PrimeMass

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {s t a b u v p D : ℕ}

theorem pp_factor (h : IsPrimePow s) (prime : Nat.Prime p) (dv : p ∣ s) :
    p = s.minFac := by
  obtain ⟨q,i,hq,rfl⟩ := power_cases h
  rw [minFac_pow_succ hq]
  exact (Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow dv)

theorem same_base (hs : IsPrimePow s) (ht : IsPrimePow t) (dv : s ∣ t) :
    s.minFac = t.minFac := pp_factor ht (Nat.minFac_prime hs.ne_one)
      ((Nat.minFac_dvd _).trans dv)

theorem different (ha : IsPrimePow a) (hb : IsPrimePow b) (no : ¬IsPrimePow (a*b)) :
    a.minFac ≠ b.minFac := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases ha
  obtain ⟨q,j,hq,rfl⟩ := power_cases hb
  rw [minFac_pow_succ hp,minFac_pow_succ hq]
  rintro rfl
  exact no ⟨p, i+1+(j+1),hp.prime,by omega,pow_add _ _ _⟩

theorem coprime_pp (ha : IsPrimePow a) (hb : IsPrimePow b)
    (ne : a.minFac ≠ b.minFac) : a.Coprime b :=
  Nat.coprime_of_dvd fun _ pr da db => ne ((pp_factor ha pr da).symm.trans (pp_factor hb pr db))

theorem same_pp (ha : IsPrimePow a) (hb : IsPrimePow b) (hu : IsPrimePow u) (hv : IsPrimePow v)
    (no : ¬IsPrimePow (a*b)) (e : a*b = u*v) (eq : a.minFac = u.minFac) :
    a = u := by
  have nab := different ha hb no
  rw [e] at no
  have nuv := different hu hv no
  exact Nat.dvd_antisymm
    ((coprime_pp ha hv (eq.symm ▸ nuv)).dvd_of_dvd_mul_right (e ▸ dvd_mul_right a b))
    ((coprime_pp hu hb (eq ▸ nab)).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right u v))

def neighbors (s D : ℕ) := (Icc 1 D).filter (fun t => IsPrimePow t ∧ t ∣ s ∧ IsPrimePow (s/t))

theorem two_neighbors (no : ¬IsPrimePow s) (D : ℕ) : (neighbors s D).card ≤ 2 := by
  rcases (neighbors s D).eq_empty_or_nonempty with z|⟨a,ha⟩
  · simp [z]
  obtain ⟨pa,da,pb⟩ := (mem_filter.mp ha).2
  have e := Nat.mul_div_cancel' da
  have n : ¬IsPrimePow (a*(s/a)) := by rwa [e]
  apply le_trans _ (card_le_two (a:=a) (b:=s/a))
  apply card_le_card
  intro u hu
  obtain ⟨pu,du,pv⟩ := (mem_filter.mp hu).2
  have f := Nat.mul_div_cancel' du
  have split := (Nat.minFac_prime pu.ne_one).dvd_mul.mp
    (show u.minFac ∣ a * (s/a) by rw [e]; exact (Nat.minFac_dvd _).trans du)
  rw [mem_insert,mem_singleton]
  rcases split with h|h
  · exact Or.inl (same_pp pa pb pu pv n (e.trans f.symm)
      (pp_factor pa (Nat.minFac_prime pu.ne_one) h).symm).symm
  · rw [mul_comm] at n e
    exact Or.inr (same_pp pb pa pu pv n (e.trans f.symm)
      (pp_factor pb (Nat.minFac_prime pu.ne_one) h).symm).symm

end Spec

end
end LocalXII
