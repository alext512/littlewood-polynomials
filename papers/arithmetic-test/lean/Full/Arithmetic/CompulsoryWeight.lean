import Arithmetic.PrimePowers
import Arithmetic.StrideProduct
import Arithmetic.OrdinaryPeriod
import Arithmetic.Higher

/-! Exact identification of the strict weight at the top threshold
with the logarithm of the compulsory odd lcm, including higher powers. -/
namespace Arithmetic
open Filter Finset
open scoped Topology ArithmeticFunction
noncomputable section

variable {s : Finset ℕ} {m k d e : ℕ}

theorem pp_coprime (hd : IsPrimePow d) (he : IsPrimePow e) (h : d.minFac ≠ e.minFac) :
    Nat.Coprime d e := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  obtain ⟨q,j,hq,rfl⟩ := power_cases he
  rw [minFac_pow_succ hp,minFac_pow_succ hq] at h
  exact ((Nat.coprime_primes hp hq).mpr h).pow _ _

theorem pp_lcm (hs : ∀ i ∈ s, IsPrimePow i) (hd : IsPrimePow d) (h : d ∣ s.lcm id) :
    ∃ e ∈ s, d ∣ e := by
  rw [← spacing_eq hs,spacing] at h
  have hc : ∀ i ∈ s.image Nat.minFac, i ≠ d.minFac → Nat.Coprime d (largestPower s i) := by
    intro i hi he
    obtain ⟨hh,hg⟩ := largestPower_mem hi
    exact pp_coprime hd (hs _ hh) (by rwa [hg,ne_comm])
  by_cases hp : d.minFac ∈ s.image Nat.minFac
  · rw [← prod_erase_mul _ _ hp] at h
    exact ⟨_,(largestPower_mem hp).1,(Nat.Coprime.prod_right (fun i hi =>
      hc i (mem_erase.mp hi).2 (mem_erase.mp hi).1)).dvd_of_dvd_mul_left h⟩
  · exact (hd.ne_one ((Nat.Coprime.prod_right (fun i hi =>
      hc i hi (by rintro rfl; contradiction))).eq_one_of_dvd h)).elim

theorem mass_lcm (hs : ∀ i ∈ s, IsPrimePow i)
    (hl : ∀ i ∈ s, ∀ j, IsPrimePow j → j ∣ i → j ∈ s) :
    mass s = Real.log (↑(s.lcm id:ℕ):ℝ) := by
  have he : s = (s.lcm id).divisors.filter IsPrimePow := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    constructor
    · exact fun hd => ⟨⟨dvd_lcm (f := id) hd,(lcm_pos hs).ne'⟩,hs _ hd⟩
    · rintro ⟨⟨h,_⟩,hd⟩
      obtain ⟨e,he,hdiv⟩ := pp_lcm hs hd h
      exact hl _ he d hd hdiv
  conv_lhs => rw [he,mass_filter]
  exact ArithmeticFunction.vonMangoldt_sum

theorem score_divisor (hd : IsPrimePow d) (he : IsPrimePow e) (heq : d ∣ e) (k : ℕ) :
    score k e ≤ score k d := by
  rw [score,score,pp_minFac hd he heq]
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    (by exact_mod_cast Nat.totient_pos.mpr hd.pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr he.pos) (Nat.totient_dvd_of_dvd heq))

theorem compulsory_mass (hm : 2 ≤ m) (k : ℕ) :
    mass (compulsory m k) = Real.log (mandatory m k) := by
  apply mass_lcm (fun _ hd => ((mem_compulsory hm).mp hd).1)
  intro e he d hd h
  obtain ⟨he,ho,hs⟩ := (mem_compulsory hm).mp he
  exact (mem_compulsory hm).mpr
    ⟨hd,fun h2 => ho (h2.trans h),hs.trans_le (score_divisor hd he h k)⟩

theorem compulsory_eq (hm : 2 ≤ m) (hk : 0 < k) :
    compulsory m k = PrimeWeight.index true ((k:ℝ)/Real.log (2*(block m:ℝ))) := by
  have hl : 0 < Real.log (2*(block m:ℝ)) := by
    rw [log_upper_edge]
    exact mul_pos (by positivity) (Real.log_pos (by norm_num))
  ext d
  rw [mem_compulsory hm,PrimeWeight.mem_index (by positivity),if_pos rfl]
  apply and_congr_right
  intro hd
  have hp := Real.log_pos (by exact_mod_cast (Nat.minFac_prime hd.ne_one).one_lt :
    (1:ℝ) < d.minFac)
  rw [PrimeWeight.weightLevel,score,div_lt_div_iff₀ hp hl,
    lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd.pos),mul_comm (Real.log _)]

theorem compulsory_weight (hm : 2 ≤ m) (hk : 0 < k) :
    Real.log (mandatory m k) = PrimeWeight.W true ((k:ℝ)/Real.log (2*(block m:ℝ))) := by
  rw [← compulsory_mass hm,compulsory_eq hm hk,PrimeWeight.W_mass]

end
end Arithmetic
