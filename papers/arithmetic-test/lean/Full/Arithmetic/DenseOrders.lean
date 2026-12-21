import Arithmetic.DenseRing
import Arithmetic.DecisionTest

/-! Retained orders by increasing trial division. Reduce the size comparison
to the binary logarithm on the smaller side before forming the product. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {d m k u v : ℕ} {s : Finset ℕ}

def primePower (d : ℕ) : Bool := decide (1 < d ∧ d.minFac ^ Nat.log d.minFac d = d)

def phi (d : ℕ) := d / d.minFac * (d.minFac - 1)

def candidates (m k u v : ℕ) := (range (trialEnd m k u v + 1)).filter fun d =>
  primePower d ∧ m*(u*phi d) ≤ Nat.log 2 (d.minFac^(k*v))

def cyclo (d : ℕ) : Vec :=
  let p := d.minFac
  sumVec (fun i => single (p^(Nat.log p d-1)*i)) p

def retainedVec (s : Finset ℕ) : Vec := prodVec cyclo (s.sort (· ≤ ·))

def orderVec (m k : ℕ) (s : Finset ℕ) : Vec :=
  times (power (minus (single 1) (single 0)) k)
    (prodVec (fun d => power (cyclo d) (multiplicity m k d)) (s.sort (· ≤ ·)))

theorem primePower_iff (d : ℕ) : primePower d = true ↔ IsPrimePow d := by
  rw [primePower,decide_eq_true_iff]
  constructor
  · rintro ⟨hd,he⟩
    refine (isPrimePow_nat_iff d).mpr ⟨d.minFac,Nat.log d.minFac d,Nat.minFac_prime hd.ne',?_,he⟩
    by_contra! h
    rw [show Nat.log d.minFac d = 0 by omega,pow_zero] at he
    omega
  intro hd
  refine ⟨hd.one_lt,?_⟩
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hp,Nat.log_pow hp.one_lt]

theorem phi_eq (hd : IsPrimePow d) : phi d = d.totient := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [phi,minFac_pow_succ hp,Nat.totient_prime_pow_succ hp,pow_succ,
    Nat.mul_div_cancel _ hp.pos]

theorem candidates_eq (m k u v : ℕ) : candidates m k u v = trial m k u v := by
  ext d
  simp only [candidates,trial,mem_filter,primePower_iff]
  refine and_congr_right (fun _ => and_congr_right fun hd => ?_)
  rw [phi_eq hd,block,← pow_mul]
  have h := pow_pos (Nat.minFac_pos d) (k*v)
  exact ⟨fun h₁ => le_of_not_gt fun h₂ => not_le_of_gt (Nat.log_lt_of_lt_pow h.ne' h₂) h₁,
    Nat.le_log_of_pow_le (by decide)⟩

theorem candidates_power (hd : d ∈ candidates m k u v) : IsPrimePow d :=
  (primePower_iff d).mp (mem_filter.mp hd).2.1

theorem cyclo_spec (hd : IsPrimePow d) : Encodes (cyclo d) (cyclotomic d ℤ) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [cyclo,minFac_pow_succ hp,cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [Nat.log_pow hp.one_lt,Nat.add_sub_cancel]
  apply sumVec_spec
  intro j
  rw [← pow_mul]
  exact single_spec _

theorem sorted_product {f : ℕ → Vec} {F : ℕ → ℤ[X]} (hf : ∀ i ∈ s, Encodes (f i) (F i)) :
    Encodes (prodVec f (s.sort (· ≤ ·))) (∏ i ∈ s, F i) := by
  have h := prodVec_spec (F:=F) (f:=f) (Finset.sort_nodup (· ≤ ·) s)
    (fun i hi => hf i ((mem_sort _).mp hi))
  rwa [sort_toFinset] at h

theorem retainedVec_spec (hs : ∀ d ∈ s, IsPrimePow d) :
    Encodes (retainedVec s) (listPoly s) :=
  sorted_product fun _ hd => cyclo_spec (hs _ hd)

theorem orderVec_spec (hs : ∀ d ∈ s, IsPrimePow d) (m k : ℕ) :
    Encodes (orderVec m k s) (orderFromList m k s) := by
  have hx : Encodes (single 1) X := by simpa only [pow_one] using single_spec 1
  exact ((hx.minus one_spec).power k).times
    (sorted_product fun _ hd => (cyclo_spec (hs _ hd)).power _)

end Arithmetic.Machine
