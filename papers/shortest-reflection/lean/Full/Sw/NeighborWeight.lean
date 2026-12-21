import Sw.NeighborLead

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

def v (μ : ℕ → ℕ) (e : ℕ) : ℝ := e.totient * (μ e:ℝ)

def binary (d e : ℕ) :=
  if e ∣ d then charge (d/e)
  else if d ∣ e then d.totient * charge (e/d) / e.totient else 0

def weight (d e : ℕ) := binary d e * Real.log 2

def total (L d : ℕ) (μ : ℕ → ℕ) :=
  ∑ e ∈ (orders L).erase d, weight d e * v μ e

theorem lower (he : e ∣ d) (hp : Nat.Prime p) (e' : d/e = p^(j+1)) :
    weight d e = Real.log p := by
  rw [weight,binary,if_pos he,e',charge_pow hp,lg,div_mul_cancel₀ _ log2pos.ne']

theorem higher (pd : 0 < d) (he : d ∣ e) (hp : Nat.Prime p) (e' : e/d = p^(j+1)) :
    weight d e = d.totient * Real.log p / e.totient := by
  have g : ¬e ∣ d := by
    intro h
    have l := one_lt_pow₀ hp.one_lt (show j+1 ≠ 0 by omega)
    rw [Nat.dvd_antisymm h he,Nat.div_self pd] at e'
    omega
  rw [weight,binary,if_neg g,if_pos he,e',charge_pow hp,lg,
    div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ log2pos.ne']

theorem term (pd : 0 < d) (pe : 0 < e) (μ : ℕ → ℕ) :
    lg (payAt d e (μ e)) ≤ binary d e*v μ e / d.totient +
      (if e ∣ d then charge (d/e) else 0) := by
  have a := Nat.totient_pos.mpr pd
  have b := Nat.totient_pos.mpr pe
  unfold payAt binary v
  by_cases le : e ∣ d
  · rw [if_pos le,if_pos le,if_pos le,lg_pow]
    have z := mul_le_mul_of_nonneg_right
      (up_round (e.totient*μ e) a) (charge_nonneg (d/e))
    rw [Nat.cast_mul] at z
    apply z.trans
    exact le_of_eq (by ring)
  rw [if_neg le,if_neg le,if_neg le,add_zero]
  by_cases hi : d ∣ e
  · rw [if_pos hi,if_pos hi,lg_pow,charge]
    exact le_of_eq (by field_simp; ring)
  rw [if_neg hi,if_neg hi,lg_one,zero_mul,zero_div]

theorem total_bound (hd : d ∈ orders L) (μ : ℕ → ℕ) :
    (∑ e ∈ (orders L).erase d, lg (payAt d e (μ e)))*Real.log 2 ≤
      total L d μ / d.totient + Real.log d := by
  have p := (orders_mem.mp hd).1
  have a := sum_le_sum (s:=(orders L).erase d) (fun e he =>
    term p (orders_mem.mp (mem_erase.mp he).2).1 μ)
  rw [sum_add_distrib,← sum_div,←sum_filter,filtered hd] at a
  have eq : (∑ t ∈ d.divisors.erase 1, charge (d/(d/t))) = lg d := by
    rw [← charge_sum p]
    exact sum_congr rfl fun t ht => by rw [Nat.div_div_self ((mem_divs p).mp ht).2 p.ne']
  rw [eq] at a
  apply (mul_le_mul_of_nonneg_right a log2pos.le).trans
  rw [add_mul,div_mul_eq_mul_div,sum_mul,lg,div_mul_cancel₀ _ log2pos.ne']
  apply le_of_eq
  unfold total weight
  congr 2
  apply sum_congr rfl
  intro i _
  ring

end Neighbor

end
end Shortest.Frequency
