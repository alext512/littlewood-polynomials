import Arithmetic.StrideProduct
import Arithmetic.SuborderCore

/-! The integral prime components of §§11 and 19. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

def part (s : Finset ℕ) (p : ℕ) := s.filter fun d => d.minFac = p
def other (s : Finset ℕ) (p : ℕ) := s.filter fun d => d.minFac ≠ p

structure Complete (s : Finset ℕ) : Prop where
  power : ∀ d ∈ s, IsPrimePow d
  below : ∀ d ∈ s, ∀ e, e ∣ d → e ≠ 1 → e ∈ s

variable {m k p q d e J l : ℕ} {a : ℝ} {s : Finset ℕ}

theorem Complete.retained_list (hm : 0 < m) (hk : 0 < k) (ha : 0 < a) :
    Complete (retained m k a) := by
  refine ⟨fun _ h => powers_primePow h,fun d hd e h he => ?_⟩
  by_cases hh : e = d
  · exact hh.symm ▸ hd
  exact (Grid.suborder hm hk ha hd h he hh).1

theorem Complete.divisors (hs : Complete s) (hp : p ∈ s.image Nat.minFac) :
    part s p = (largestPower s p).divisors.erase 1 := by
  obtain ⟨hj,hp'⟩ := largestPower_mem hp
  have ht := hs.power _ hj
  ext d
  rw [part,mem_filter,mem_erase,Nat.mem_divisors]
  constructor
  · rintro ⟨hd,h⟩
    exact ⟨(hs.power d hd).ne_one,power_dvd_of_le (hs.power d hd) ht (h.trans hp'.symm)
      (le_sup (f := id) (mem_filter.mpr ⟨hd,h⟩)),ht.ne_zero⟩
  · rintro ⟨hd,he,_⟩
    refine ⟨hs.below _ hj _ he hd,?_⟩
    obtain ⟨q,i,hq,h⟩ := power_cases ht
    rw [h] at he hp'
    obtain ⟨r,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp he
    cases r with
    | zero => simp at hd
    | succ r =>
      rw [minFac_pow_succ hq] at hp' ⊢
      exact hp'

theorem product_ones (hj : 0 < J) :
    listPoly (J.divisors.erase 1) = ones ℤ J := by
  have h1 : 1 ∈ J.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hj.ne'⟩
  apply mul_left_cancel₀ (show (X-1 : ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ))
  have he := prod_cyclotomic_eq_X_pow_sub_one hj ℤ
  rw [← mul_prod_erase _ _ h1,cyclotomic_one] at he
  rw [listPoly,he,ones,mul_comm (X-1),geom_sum_mul]

theorem Complete.product (hs : Complete s) (hp : p ∈ s.image Nat.minFac) :
    listPoly (part s p) = ones ℤ (largestPower s p) := by
  rw [hs.divisors hp,product_ones (hs.power _ (largestPower_mem hp).1).pos]

theorem split (s : Finset ℕ) (p : ℕ) :
    listPoly s = listPoly (part s p) * listPoly (other s p) := by
  exact (prod_filter_mul_prod_filter_not s (fun d => d.minFac = p) (fun d => cyclotomic d ℤ)).symm

theorem coprime (hs : ∀ d ∈ s, IsPrimePow d) (p : ℕ) :
    IsCoprime (listPoly (part s p)) (listPoly (other s p)) := by
  apply IsCoprime.prod_left
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  apply IsCoprime.prod_right
  intro e h
  obtain ⟨hh,hp⟩ := mem_filter.mp h
  exact scalar_cross (hs _ hd) (hs _ hh) (fun ht => hp (ht.symm.trans he))

theorem pairwise (hs : ∀ d ∈ s, IsPrimePow d) (hne : p ≠ q) :
    IsCoprime (listPoly (part s p)) (listPoly (part s q)) := by
  refine (coprime hs p).of_isCoprime_of_dvd_right (list_dvd ?_)
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,fun h => hne (h.symm.trans he)⟩

end
end Arithmetic.Component
