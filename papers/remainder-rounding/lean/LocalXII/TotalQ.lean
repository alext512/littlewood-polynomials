import LocalXII.Coin
import LocalXII.ApplyD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem book_divisor {l : Book} (sz : LeanBook D l) (long : 100*D^7 ≤ n) :
    0 < totalDiv D n l ∧ totalDiv D n l ≤ 2^shiftBits D n := by
  have est : 0 < totalDiv D n l ∧ totalDiv D n l ≤ 2^(l.length*stepBits D n) := by
    have mem := sz.2
    clear sz
    induction l with
    | nil => simp [totalDiv]
    | cons e l ih =>
      have u := token_bound (mem e (List.mem_cons_self ..)) long
      have v := ih (fun i hi => mem i (List.mem_cons_of_mem _ hi))
      rw [totalDiv,List.length_cons,Nat.succ_mul,pow_add]
      exact ⟨Nat.mul_pos v.1 u.1,Nat.mul_le_mul v.2 u.2⟩
  exact ⟨est.1,est.2.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ sz.1))⟩

theorem to_word {p : Vec G} (h : ∀ i, Whole q (p i)) :
    Scales q (toWord G p) := by
  intro i
  rw [toWord,Compression.site]
  split
  next => exact h _
  next => exact whole_zero _

theorem local_denominator (hp : G.Monic) (hd : 1 ≤ D) (long : 100*D^7 ≤ n)
    {p : Vec G} (h : ∀ i, Whole q (p i))
    {x : Data} (plan : Plan m n D mode G T p x) (small : Reduced n D x) :
    0 < totalDiv D n x.logs ∧ totalDiv D n x.logs ≤ 2^shiftBits D n ∧
    Covers (q*totalDiv D n x.logs) D n mode x.logs := by
  have two : 2 ≤ n := by have := (long_enough hd long).1; omega
  have est := book_divisor small.small long
  exact ⟨est.1,est.2,data_scale hp two (to_word h) plan⟩

end Cost

end
end LocalXII
