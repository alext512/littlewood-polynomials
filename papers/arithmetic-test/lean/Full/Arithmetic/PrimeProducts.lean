import Arithmetic.Regime

/-! Compare the lcm with the product of precisely its large primes.
No multiplicity from the small-base components enters the main term. -/
namespace Arithmetic
open Finset
open scoped Classical ArithmeticFunction
noncomputable section

def primeProduct (s : Finset ℕ) := ∏ d ∈ s, d
def heavy (m : ℕ) (s : Finset ℕ) := s.filter fun d => Large m d.minFac
def smallProduct (m : ℕ) := ∏ p ∈ (range (smallEnd m)).filter Nat.Prime, p^(Nat.log p (m^5))

variable {s t : Finset ℕ} {m k n p d : ℕ}

theorem primeProduct_pos (h : ∀ p ∈ s, Nat.Prime p) : 0 < primeProduct s :=
  prod_pos fun p hp => (h p hp).pos

theorem primeProduct_log (h : ∀ p ∈ s, Nat.Prime p) :
    Real.log (primeProduct s:ℝ) = mass s := by
  rw [primeProduct,Nat.cast_prod,Real.log_prod]
  · exact sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (h p hp)).symm
  · exact fun p hp => by exact_mod_cast (h p hp).ne_zero

theorem primeProduct_dvd (h : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ n) :
    primeProduct s ∣ n := by
  unfold primeProduct
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one_dvd _
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have he := h p (mem_insert_self _ _)
    have hh (q : ℕ) (hq : q ∈ s) := h q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes he (hh q hq)).mpr (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hh (fun q hq => hd q (mem_insert_of_mem hq)))

theorem mem_heavy : d ∈ heavy m s ↔ d ∈ s ∧ Large m d.minFac := mem_filter

theorem heavy_prime (hm : Broad m) (hk : k ≤ cap m) (hs : s ⊆ full m k) :
    ∀ p ∈ heavy m s, Nat.Prime p :=
  fun _ hp => hm.large_prime hk (hs (mem_heavy.mp hp).1) (mem_heavy.mp hp).2

theorem smallProduct_pos (m : ℕ) : 0 < smallProduct m :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

theorem smallProduct_log (hm : 0 < m) : Real.log (smallProduct m:ℝ) ≤ baseCost m := by
  have hh : 0 < m^5 := pow_pos hm _
  rw [smallProduct,Nat.cast_prod,Real.log_prod]
  · have hu := (card_filter_le (range (smallEnd m)) Nat.Prime).trans_eq (card_range _)
    refine (sum_le_card_nsmul _ _ (Real.log (↑(m^5:ℕ):ℝ)) ?_).trans ?_
    · intro p hp
      have := (mem_filter.mp hp).2.pos
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p hh.ne')
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (Real.log_natCast_nonneg _)
  · intro p hp
    have := (mem_filter.mp hp).2.pos
    positivity

theorem smallProduct_dvd (hm : 0 < m) (hd : IsPrimePow d) (hu : d ≤ m^5)
    (hl : ¬Large m d.minFac) : d ∣ smallProduct m := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hp,not_large hm] at hl
  have hh := Nat.le_log_of_pow_le hp.one_lt hu
  exact (pow_dvd_pow p hh).trans (dvd_prod_of_mem (fun p => p^(Nat.log p (m^5)))
    (mem_filter.mpr ⟨mem_range.mpr hl,hp⟩))

theorem full_size (hm : Room m) (hk : k ≤ cap m) (hd : d ∈ full m k) : d ≤ m^5 := by
  have := hm.1
  exact extra_le hm.1 hm.2.1 hk (full_sub (by omega) hd)

theorem lcm_upper_dvd (hm : Room m) (hk : k ≤ cap m) (hs : s ⊆ full m k) :
    s.lcm id ∣ smallProduct m * primeProduct (heavy m s) := by
  apply Finset.lcm_dvd
  intro d hd
  by_cases hl : Large m d.minFac
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_heavy.mpr ⟨hd,hl⟩)) _
  · have := hm.1
    exact dvd_mul_of_dvd_left (smallProduct_dvd (by omega) (powers_primePow (hs hd))
      (full_size hm hk (hs hd)) hl) _

theorem lcm_pos (hs : ∀ d ∈ s, IsPrimePow d) : 0 < s.lcm id := by
  rw [Nat.pos_iff_ne_zero,ne_eq,Finset.lcm_eq_zero_iff]
  rintro ⟨d,hd,he⟩
  exact (hs d hd).ne_zero he

theorem lcm_log_upper (hm : Broad m) (hk : k ≤ cap m) (hs : s ⊆ full m k) :
    Real.log (↑(s.lcm id:ℕ):ℝ) ≤ baseCost m + mass (heavy m s) := by
  have he := heavy_prime hm hk hs
  have ha := smallProduct_pos m
  have hb := primeProduct_pos he
  have hh := Nat.le_of_dvd (mul_pos ha hb) (lcm_upper_dvd hm.room hk hs)
  have := hm.room.1
  have hl := lcm_pos (s := s) (fun _ hd => powers_primePow (hs hd))
  refine (Real.log_le_log (by exact_mod_cast hl)
    (by exact_mod_cast hh : (↑(s.lcm id:ℕ):ℝ) ≤ (smallProduct m:ℝ)*primeProduct (heavy m s))).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),primeProduct_log he]
  exact add_le_add (smallProduct_log (by omega)) le_rfl

end
end Arithmetic
