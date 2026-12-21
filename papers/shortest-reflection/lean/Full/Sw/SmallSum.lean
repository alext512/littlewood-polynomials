import Sw.TuneNumber

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}

theorem octaves (n j : ℕ) :
    ∑ i ∈ range (2^j), n/(i+1) ≤ (j+1)*n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.succ_mul (j+1)]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _ ∈ range (2^j), n/2^j := by
        apply sum_le_sum
        intro i _
        exact Nat.div_le_div_left (by omega) (by positivity)
      _ ≤ n := by rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_div_le ..

theorem sum_orders (s : Frame) :
    ∑ v ∈ s.tests, s.U / idx v ≤ (s.x+1)*s.U := by
  rw [← sum_image s.unique (f:=fun i => s.U / i)]
  have sub : s.tests.image idx ⊆ range (s.U+1) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ.mpr (Frame.member.mp hv).2.1)
  apply (sum_le_sum_of_subset sub).trans
  rw [sum_range_succ',Nat.div_zero,add_zero]
  exact octaves s.U s.x

theorem phi_twice (p : Nat.Prime v.1) : idx v ≤ 2*(idx v).totient := by
  rw [idx,Nat.totient_prime_pow p (Nat.succ_pos v.2),Nat.succ_sub_one,pow_succ,
      ←mul_assoc,mul_comm 2,mul_assoc]
  have := p.two_le
  exact Nat.mul_le_mul_left _ (by omega)

theorem multiple_cost (h : 2*s.cap ≤ s.U) (a : v ∈ s.tests) :
    s.count v ≤ s.U/idx v + 1 := by
  rw [Frame.count]
  split
  · exact (Nat.div_le_div_right s.room).trans (Nat.le_succ _)
  split
  · exact Nat.le_add_left 1 _
  have t := Nat.totient_pos.mpr (idx_pos a)
  have g : up s.cap (idx v).totient ≤ s.cap/(idx v).totient + 1 := by
    rw [up]
    apply (Nat.div_le_div_right (Nat.sub_le _ _)).trans
    rw [Nat.add_div_right _ t]
  apply g.trans
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (idx_pos a)).mpr
  calc
    _ ≤ s.cap/(idx v).totient * (2*(idx v).totient) :=
      Nat.mul_le_mul_left _ (phi_twice (Frame.member.mp a).1)
    _ = 2*(s.cap/(idx v).totient * (idx v).totient) := by ring
    _ ≤ s.U := (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans h

theorem sum_counts (s : Frame) (h : 2*s.cap ≤ s.U) :
    ∑ v ∈ s.tests, s.count v ≤ (s.x+2)*s.U := by
  apply (sum_le_sum fun _ a => multiple_cost h a).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.succ_mul (s.x+1)]
  exact Nat.add_le_add (sum_orders s) s.card

end Little

end
end Shortest.Frequency
