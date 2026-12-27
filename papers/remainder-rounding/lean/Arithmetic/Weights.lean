import Arithmetic.SideLog

/-! The interaction between distinct orders is supported on ratios which
are positive powers of primes. The lower half of a row is bounded by the
divisor sum of the von Mangoldt function. -/
namespace Arithmetic
open Finset
open scoped ArithmeticFunction
noncomputable section

def upCost (d e : ℕ) := downCost e d * d.totient / e.totient
def edge (d e : ℕ) := downCost d e + upCost d e
def heft (f : ℕ → ℕ) (d : ℕ) := (f d:ℝ) * d.totient
def row (s : Finset ℕ) (d : ℕ) (f : ℕ → ℕ) := ∑ e ∈ s, edge d e * heft f e

variable {d e D m : ℕ} {s : Finset ℕ} {f p : ℕ → ℕ} {L : ℝ}

theorem up_nonneg (d e : ℕ) : 0 ≤ upCost d e :=
  div_nonneg (mul_nonneg (down_nonneg _ _) (by positivity)) (by positivity)

theorem edge_nonneg (d e : ℕ) : 0 ≤ edge d e :=
  add_nonneg (down_nonneg _ _) (up_nonneg _ _)

theorem heft_nonneg (f : ℕ → ℕ) (d : ℕ) : 0 ≤ heft f d := by
  unfold heft
  positivity

theorem down_iff : downCost d e ≠ 0 ↔ e ∣ d ∧ IsPrimePow (d/e) := by
  by_cases hd : e ∣ d
  · rw [downCost,if_pos hd,ArithmeticFunction.vonMangoldt_ne_zero_iff,and_iff_right hd]
  · simp [downCost,hd]

theorem edge_one (_hd : 0 < d) : edge d 1 = Λ d := by
  have hh : downCost 1 d = 0 := by
    by_cases h : d ∣ 1
    · simp [downCost,Nat.dvd_one.mp h]
    · simp [downCost,h]
  rw [edge,upCost,hh]
  simp [downCost]

theorem edge_mul (he : 0 < e) (d : ℕ) (f : ℕ → ℕ) :
    edge d e * heft f e =
    (f e:ℝ) * (downCost d e * e.totient + downCost e d * d.totient) := by
  have hφ : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he
  rw [edge,upCost,heft]
  field_simp
  ring

theorem down_sum (hd : 0 < d) (s : Finset ℕ) :
    ∑ e ∈ s, downCost d e ≤ Real.log d := by
  let t := s.filter (fun e => e ∣ d)
  have he : ∑ e ∈ s, downCost d e = mass (t.image (d/·)) := by
    rw [mass,sum_image]
    · simp only [t,sum_filter,downCost]
    · intro i hi j hj hij
      rw [← Nat.div_div_self (mem_filter.mp hi).2 hd.ne',hij,Nat.div_div_self (mem_filter.mp hj).2 hd.ne']
  rw [he]
  apply mass_le_log hd
  intro i hi _
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact Nat.div_dvd_of_dvd (mem_filter.mp he).2

theorem up_le (hd : 0 < d) (he : 0 < e) (h : d ∣ e) :
    upCost d e ≤ 2 * Λ (e/d) * ((e/d:ℕ):ℝ)⁻¹ := by
  have hφ : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he
  have ht := Nat.div_pos (Nat.le_of_dvd he h) hd
  rw [upCost,downCost,if_pos h]
  by_cases hp : IsPrimePow (e/d)
  · have hb : (d.totient:ℝ) * ((e/d:ℕ):ℝ) ≤ 2 * e.totient := by
      have hw := Nat.totient_super_multiplicative d (e/d)
      rw [Nat.mul_div_cancel' h] at hw
      exact_mod_cast (Nat.mul_le_mul_left _ (twice_totient hp)).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hw)
    rw [← div_eq_mul_inv,div_le_div_iff₀ hφ (by positivity)]
    rw [mul_assoc,mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem up_sum (hd : 0 < d) (hs : s ⊆ Icc 1 D) :
    ∑ e ∈ s, upCost d e ≤ 2 * Real.log D * (2 * Real.log (D+1:ℝ)) := by
  let t := s.filter (fun e => d ∣ e)
  have hv : t.image (·/d) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨he,hde⟩ := mem_filter.mp he
    obtain ⟨he0,heD⟩ := mem_Icc.mp (hs he)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd he0 hde) hd,(Nat.div_le_self _ _).trans heD⟩
  have h1 : ∑ e ∈ t, upCost d e = ∑ e ∈ s, upCost d e := by
    apply sum_subset (filter_subset _ _)
    intro e he hn
    simp [upCost,downCost,show ¬d ∣ e from fun h => hn (mem_filter.mpr ⟨he,h⟩)]
  rw [← h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le hv)
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg D)))
  rw [mul_sum,sum_image]
  · apply sum_le_sum
    intro e he
    obtain ⟨he,hde⟩ := mem_filter.mp he
    obtain ⟨he0,heD⟩ := mem_Icc.mp (hs he)
    refine (up_le hd he0 hde).trans ?_
    have hl := ArithmeticFunction.vonMangoldt_le_log (n := e/d)
    have ht := Nat.div_pos (Nat.le_of_dvd he0 hde) hd
    have hu := hl.trans (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.div_le_self e d).trans heD : ((e/d:ℕ):ℝ) ≤ D))
    exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
  · intro i hi j hj
    exact (Nat.div_left_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2).mp

end
end Arithmetic
