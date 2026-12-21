import Sw.BitTargets

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem selector (p : 0 < Q) (V : Table n k) (s : Sample n) (x : Fin n → ℤ)
    (b : ∀ j, |(out V s - reading V x) j| < (Q:ℤ)) :
    ∑ a : Mode k Q, character (out V s - reading V x) a =
      if out V s = reading V x then (Q:ℂ)^k else 0 := by
  unfold character
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin Q)
    (fun t a => char1 Q ((out V s - reading V x) t) a)]
  simp only [one_column p (b _)]
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem reduce (x : ℝ) (t : ℤ) :
    cis (2*π*t*center x) = cis (2*π*t*x) := by
  have e : 2*π*t*x = 2*π*t*center x + 2*π*((t*⌊x+1/2⌋:ℤ):ℝ) := by
    unfold center
    push_cast
    ring
  rw [e,cis_add,cis_turn,mul_one]

theorem bits_exchange (V : Table n k) (y : Fin n → ℤ) (a : Mode k Q) :
    ∏ j, cis (2*π*y j*angles V a j) = character (reading V y) a := by
  unfold character char1
  simp only [angles,reduce]
  rw [← cis_sum,← cis_sum]
  congr 1
  simp only [angular,Biased.step,reading,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  ring

def term (V : Table n k) (w : Bias n) (x : Fin n → ℤ) (a : Mode k Q) : ℂ :=
  cis (-2*π*∑ i, (x i:ℝ)*angles V a i) *
    ∏ i, (1-(prob (w i):ℂ)+(prob (w i):ℂ)*cis (2*π*angles V a i))

theorem bit_factor (w t : ℝ) :
    (1-(prob w:ℂ)+(prob w:ℂ)*cis (2*π*t)) =
    ∑ b : Bool, (tilt w b:ℂ)*cis (2*π*bit b*t) := by
  rw [Fintype.sum_bool]
  simp [tilt,prob,bit,Biased.sign]
  ring

theorem expectation (V : Table n k) (w : Bias n) (x : Fin n → ℤ) (a : Mode k Q) :
    term V w x a = ∑ s : Sample n, (Biased.weight w s:ℂ)*character (out V s - reading V x) a := by
  rw [term]
  simp only [bit_factor]
  rw [←independent w (fun i b => cis (2*π*bit b*angles V a i)),mul_sum]
  apply sum_congr rfl
  intro s _
  rw [difference,←bits_exchange,mul_left_comm,←cis_sum,←cis_sum,←cis_add,mul_sum,←sum_add_distrib]
  congr 2
  exact sum_congr rfl fun _ _ => by push_cast; ring

end Coins
end Criteria

end
end Shortest.Frequency
