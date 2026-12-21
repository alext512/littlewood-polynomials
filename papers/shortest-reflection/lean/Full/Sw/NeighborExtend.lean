import Sw.NeighborPay
import Sw.PlainPhase

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

def widen (L : ℕ) (μ : ℕ → ℕ) (i : ℕ) := if i ≤ L then μ i else 0

theorem absent (pd : 0 < d) (ne : e ≠ d) : price d e 0 = 1 := by
  unfold price
  split
  next h =>
    have p := Nat.totient_pos.mpr (Nat.zero_lt_of_lt (large_quot h pd ne))
    rw [show up 0 (d/e).totient = 0 from Nat.eq_zero_of_le_zero ((up_le p).mpr (by simp)),
      pow_zero]
  split <;> simp

theorem enlarge (r : Restriction L k q n G μ) (hl : L ≤ t) (pos : 0 < q)
    (bound : q ≤ L) : Restriction t k q n G (widen L μ) := by
  constructor
  · intro i hi
    have pi := (orders_mem.mp hi).1
    unfold widen
    split
    next h => exact r.lower i (orders_mem.mpr ⟨pi,h⟩)
    next h =>
      have x : i ≠ 1 := by omega
      have u : ¬ i ∣ q := fun c => h ((Nat.le_of_dvd pos c).trans bound)
      rw [base,if_neg x,if_neg u]
  · intro i hi
    unfold widen
    split
    next h => exact (r.upper i (orders_mem.mpr ⟨(orders_mem.mp hi).1,h⟩)).trans hl
    exact Nat.zero_le _
  · intro d hd ex
    have pd := (orders_mem.mp hd).1
    have dl : d ≤ L := by
      by_contra x
      rw [widen,if_neg x] at ex
      omega
    have s : (orders L).erase d ⊆ (orders t).erase d := by
      intro i hi
      obtain ⟨a,b⟩ := mem_erase.mp hi
      have h := orders_mem.mp b
      exact mem_erase.mpr ⟨a,orders_mem.mpr ⟨h.1,h.2.trans hl⟩⟩
    rw [widen,if_pos dl] at ex
    have z := r.pay d (orders_mem.mpr ⟨pd,dl⟩) ex
    dsimp only at z ⊢
    rw [show widen L μ d = μ d from if_pos dl]
    apply z.trans
    have w : (∑ e ∈ (orders L).erase d, lg (price d e (widen L μ e))) =
        ∑ e ∈ (orders t).erase d, lg (price d e (widen L μ e)) :=
      sum_subset s fun e he nem => by
        obtain ⟨u,v⟩ := mem_erase.mp he
        have x := (orders_mem.mp v).1
        have f : ¬ e ≤ L := fun a => nem (mem_erase.mpr ⟨u,orders_mem.mpr ⟨x,a⟩⟩)
        rw [widen,if_neg f,absent pd u,lg_one]
    rw [←w]
    apply le_of_eq
    exact sum_congr rfl fun e he => by rw [widen,if_pos (orders_mem.mp (mem_erase.mp he).2).2]

end Neighbor

end
end Shortest.Frequency
