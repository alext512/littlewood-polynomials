import Sw.Digits
import Reflection.Sites

namespace Shortest
open Polynomial Finset Rays Reflection

theorem slot_weight (n d i : ℕ) (f : Word) :
    slot d i (poly n f) = Reflection.weight n d f i := by
  simp only [Reflection.weight,sites,sum_filter,poly,Obstruction.polynomial,map_sum,read_term]

def exponent (p a k i : ℕ) := if i = 0 then k else p^(a+1-i)-1

theorem cost_independent (p a k u v : ℕ) :
    cost p (exponent p a k) u = cost p (exponent p a v) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [cost,cost,ih]
    simp [exponent]

def Room (p a L K : ℕ) :=
  ∀ i < a, let r := p^(a-i)-1
           r-1+p^i+(L*r+1)*((p-1)*p^i) ≤ K

variable {p a L K k s ρ n : ℕ} {f : Word}

theorem powered (hp : Nat.Prime p) (e L r : ℕ) (le : n ≤ p^L)
    (hs : Signs n f) (ho : Vanishes n k f)
    (room : r-1+p^e+(L*r+1)*((p-1)*p^e) ≤ k) :
    (X^(p^(e+1))-1)^r ∣ poly n f := by
  rw [pow_succ' p]
  apply lower_cycle hp ⟨e,rfl⟩ hs ho room
  have hn := Nat.pow_le_pow_left le r
  rw [← pow_mul] at hn
  exact lt_of_le_of_lt hn (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))

theorem levels (hp : Nat.Prime p) (room : Room p a L K) (le : n ≤ p^L)
    (hk : K ≤ k) (hs : Signs n f) (ho : Vanishes n k f) :
    Level p ((p-1)*p^a) (cost p (exponent p a 0) a + k) (poly n f) := by
  rw [cost_independent p a 0 a k]
  have c := criterion hp (exponent p a k) (fun i => L*(p^(a-i)-1)+1) a hs ho
  have hz : exponent p a k 0 = k := by simp [exponent]
  apply c hz.le
  intro i hi
  simp only [exponent,Nat.succ_ne_zero,if_false,Nat.add_sub_add_right]
  refine ⟨(room i hi).trans hk,?_⟩
  have hn := Nat.pow_le_pow_left le (p^(a-i)-1)
  rw [← pow_mul] at hn
  exact lt_of_le_of_lt hn (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))

theorem parent_zero (hp : Nat.Prime p) (room : Room p a L K) (le : n ≤ p^L)
    (hk : K ≤ k) (hs : Signs n f) (ho : Vanishes n k f) (ha : 0 < a) :
    X^(p^a)-1 ∣ poly n f := by
  cases a with
  | zero => omega
  | succ e =>
    have h := room e (by omega)
    simp only [show e+1-e = 1 by omega,pow_one] at h
    have H := powered hp e L (p-1) le hs ho (h.trans hk)
    have h1 := (pow_dvd_pow _ (show 1 ≤ p-1 from Nat.sub_pos_of_lt hp.one_lt)).trans H
    rwa [pow_one] at h1

theorem primary {d : ℕ} (hp : Nat.Prime p) (room : Room p a L K)
    (ha : 0 < a) (le : n ≤ p^L) (hk : K ≤ k) (hs : Signs n f) (ho : Vanishes n k f)
    (h1 : 0 < s) (h2 : s < p) (hr : ρ < p^a)
    (size : p^a*s+ρ+d*((p-1)*p^a) ≤ cost p (exponent p a 0) a+k) :
    ∃ z, Profile p (p^a) d s ρ (poly n f) z :=
  profile hp ⟨a,rfl⟩ h1 h2 hr ((levels hp room le hk hs ho).lower size)
    (parent_zero hp room le hk hs ho ha)

end Shortest
