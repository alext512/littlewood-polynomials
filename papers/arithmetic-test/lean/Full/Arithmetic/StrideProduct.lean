import Arithmetic.Enumeration
import Arithmetic.PrimeProducts

/-! The column period of §25 includes the largest power of every
retained base, with no exception for the even base. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def largestPower (s : Finset ℕ) (p : ℕ) := (s.filter fun d => d.minFac = p).sup id
def spacing (s : Finset ℕ) := ∏ p ∈ s.image Nat.minFac, largestPower s p

variable {s : Finset ℕ} {m k d p q : ℕ} {a : ℝ}

theorem largestPower_mem (hp : p ∈ s.image Nat.minFac) :
    largestPower s p ∈ s ∧ (largestPower s p).minFac = p := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  let t := s.filter fun b => b.minFac = d.minFac
  have ht : t.Nonempty := ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image t id ht
  have he : largestPower s d.minFac = b := le_antisymm (Finset.sup_le hmax) (le_sup (f := id) hb)
  rw [he]
  exact mem_filter.mp hb

theorem largestPower_coprime (hs : ∀ d ∈ s, IsPrimePow d)
    (hp : p ∈ s.image Nat.minFac) (hq : q ∈ s.image Nat.minFac) (he : p ≠ q) :
    Nat.Coprime (largestPower s p) (largestPower s q) := by
  obtain ⟨hp',ep⟩ := largestPower_mem hp
  obtain ⟨hq',eq⟩ := largestPower_mem hq
  obtain ⟨u,i,hu,h⟩ := power_cases (hs _ hp')
  obtain ⟨v,j,hv,g⟩ := power_cases (hs _ hq')
  rw [h,minFac_pow_succ hu] at ep
  rw [g,minFac_pow_succ hv] at eq
  rw [h,g,ep,eq]
  subst u v
  exact ((Nat.coprime_primes hu hv).mpr he).pow _ _

theorem spacing_eq (hs : ∀ d ∈ s, IsPrimePow d) : spacing s = s.lcm id := by
  apply Nat.dvd_antisymm
  · suffices ∀ t ⊆ s.image Nat.minFac, (∏ p ∈ t, largestPower s p) ∣ s.lcm id from
      this _ (Subset.refl _)
    intro t ht
    induction t using Finset.induction_on with
    | empty => rw [prod_empty]; exact one_dvd _
    | @insert p t hp ih =>
      have he := ht (mem_insert_self _ _)
      have hd : t ⊆ s.image Nat.minFac := fun _ h => ht (mem_insert_of_mem h)
      have hc : Nat.Coprime (largestPower s p) (∏ q ∈ t, largestPower s q) :=
        Nat.Coprime.prod_right fun q hq => largestPower_coprime hs he (hd hq)
          (by rintro rfl; contradiction)
      rw [prod_insert hp]
      exact hc.mul_dvd_of_dvd_of_dvd (Finset.dvd_lcm (f := id) (largestPower_mem he).1) (ih hd)
  · apply Finset.lcm_dvd
    intro d hd
    have hp := mem_image_of_mem Nat.minFac hd
    obtain ⟨he,hq⟩ := largestPower_mem hp
    exact (power_dvd_of_le (hs _ hd) (hs _ he) hq.symm
      (le_sup (f := id) (mem_filter.mpr ⟨hd,rfl⟩))).trans (dvd_prod_of_mem _ hp)

theorem spacing_pos (hs : ∀ d ∈ s, IsPrimePow d) : 0 < spacing s := by
  rw [spacing_eq hs]
  exact lcm_pos hs

theorem spacing_dvd (hs : ∀ d ∈ s, IsPrimePow d) (hd : d ∈ s) : d ∣ spacing s := by
  rw [spacing_eq hs]
  exact Finset.dvd_lcm (f := id) hd

theorem spacing_multiple (hm : 2 ≤ m) (hk : k ≤ cap m) (ha : Allowed m a) :
    orderPoly m k * listPoly (retained m k a) ∣ (X ^ spacing (retained m k a) - 1) ^ (k+1) := by
  let t := retained m k a
  have hs : ∀ d ∈ t, IsPrimePow d := fun _ hd => powers_primePow hd
  have h1 : 1 ∉ t := fun h => (hs _ h).ne_one rfl
  have hj := spacing_pos hs
  have hsub : insert 1 t ⊆ (spacing t).divisors := by
    intro d hd
    refine Nat.mem_divisors.mpr ⟨?_,hj.ne'⟩
    rcases mem_insert.mp hd with rfl|hd
    · exact one_dvd _
    · exact spacing_dvd hs hd
  have ho : orderPoly m k = (X-1)^k * ∏ d ∈ t, cyclotomic d ℤ ^ mult m k d :=
    orderPoly_eq _ hs fun d hd h => of_not_not fun hn =>
      (ne_of_gt h) (outside_zero hm hk ha hd hn)
  change orderPoly m k * listPoly t ∣ (X ^ spacing t - 1) ^ (k+1)
  rw [← prod_cyclotomic_eq_X_pow_sub_one hj ℤ,ho,mul_assoc,listPoly,← prod_mul_distrib]
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _
    (fun d => cyclotomic d ℤ) hsub) (k+1))
  rw [prod_insert h1,cyclotomic_one,mul_pow,← prod_pow]
  apply mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ k))
  apply prod_dvd_prod_of_dvd
  intro d _
  rw [← pow_succ]
  exact pow_dvd_pow _ (Nat.succ_le_succ (mult_le _ _ _))

end
end Arithmetic
