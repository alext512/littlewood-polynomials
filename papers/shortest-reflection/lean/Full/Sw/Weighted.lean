import Sw.Target
import Rays.Coefficients
import Rays.Words

/-! Vanishing on lower cycles for rows weighted by ordinary powers. -/
namespace Shortest
open Polynomial Finset Reflection

def weight (f : Word) (b : ℕ) : Word := fun i => f i * (i:ℤ)^b

def row (n : ℕ) (f : Word) (b d i : ℕ) :=
  ∑ j ∈ range n, if j % d = i then weight f b j else 0

variable {n b k j m p d i : ℕ} {f : Word}

theorem order_weight (h : Vanishes n k f) : Vanishes n (k-b) (weight f b) := by
  intro t ht
  simpa only [moment,weight,pow_add,mul_assoc] using h (b+t) (by omega)

theorem row_slot (n : ℕ) (f : Word) (b d i : ℕ) :
    Rays.slot d i (poly n (weight f b)) = row n f b d i := by
  simp only [poly,Obstruction.polynomial,map_sum,Rays.read_term,row]

theorem row_dvd (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (h : Vanishes n k f) (size : b + m + j*((p-1)*m) ≤ k) (i : ℕ) :
    (p:ℤ)^j ∣ row n f b (p*m) i := by
  rw [← row_slot]
  exact Rays.on_cycle hp hm (k:=k-b) (by omega) (order_iff.mp (order_weight h)) i

theorem row_bound (s : Signs n f) (b d i : ℕ) :
    |row n f b d i| ≤ (n:ℤ)^(b+1) := by
  unfold row
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, (n:ℤ)^b := by
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      split
      · have ha : |f t| = 1 := by rcases s _ ht' with e|e <;> simp [e]
        rw [weight,abs_mul,ha,one_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg t)]
        exact pow_le_pow_left₀ (Int.natCast_nonneg t) (by omega) b
      · rw [abs_zero]
        exact pow_nonneg (Int.natCast_nonneg _) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,pow_succ']

theorem row_vanish (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (s : Signs n f) (h : Vanishes n k f)
    (size : b + m + j*((p-1)*m) ≤ k) (cap : n^(b+1) < p^j) (i : ℕ) :
    row n f b (p*m) i = 0 := by
  have hd := row_dvd hp hm h size i
  have hl := row_bound s b (p*m) i
  have hc : (n:ℤ)^(b+1) < (p:ℤ)^j := by exact_mod_cast cap
  by_contra hn
  have le := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)
  omega

theorem row_total (n : ℕ) (f : Word) (d i : ℕ) :
    row n f 0 d i = Rays.total (fun j : Fin n => f j.val) d i := by
  rw [Rays.total,Rays.fiber,sum_filter]
  simp only [row,weight,pow_zero,mul_one]
  exact (Fin.sum_univ_eq_sum_range (fun j => if j % d = i then f j else 0) n).symm

theorem row_capacity (s : Signs n f) (hd : 0 < d) (hi : i < d) :
    Rays.Bounds (Rays.size n d i) (row n f 0 d i) := by
  rw [row_total]
  exact Rays.total_bounds (fun j => s _ j.isLt) hd hi

end Shortest
