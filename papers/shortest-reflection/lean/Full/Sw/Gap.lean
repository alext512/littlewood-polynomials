import Sw.Norm

namespace Shortest.Edge
open Reflection

variable {p t m d r c a n k : ℕ} {u : Word}

theorem round_gap (pos : 0 < p) (e : 0 < m)
    (expo : 2*d*t ≤ r*m) (low : (c^2)^t * p^r < m^t) :
    (c^2)^m * p^(2*d) < m^m := by
  apply lt_of_not_ge
  intro hn
  have cmp := Nat.pow_le_pow_left hn t
  apply not_lt_of_ge cmp
  calc
    _ = ((c^2)^t)^m * p^(2*d*t) := by
      rw [mul_pow,←pow_mul (c^2) m t,←pow_mul p (2*d) t,←pow_mul (c^2) t m,Nat.mul_comm m t]
    _ ≤ ((c^2)^t)^m * p^(r*m) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos expo)
    _ = ((c^2)^t * p^r)^m := by rw [mul_pow,pow_mul p]
    _ < (m^t)^m := Nat.pow_lt_pow_left low e.ne'
    _ = _ := by rw [←pow_mul,←pow_mul,mul_comm]

theorem strict (pos : 0 < p) (eq : a*m = k+d)
    (gap : (c^2)^m * p^(2*d) < m^m) (l : n+p ≤ c*p^a) :
    ((n+p)^2)^m < m^m * (p^k)^2 := by
  calc
    _ ≤ ((c*p^a)^2)^m := Nat.pow_le_pow_left (Nat.pow_le_pow_left l _) _
    _ = (c^2)^m * (p^(a*m))^2 := by
      rw [mul_pow,mul_pow,←pow_mul (p^a) 2 m,Nat.mul_comm 2 m,pow_mul (p^a) m 2,pow_mul p a m]
    _ = ((c^2)^m*p^(2*d)) * (p^k)^2 := by
      rw [eq,pow_add,mul_pow,pow_mul p 2 d]
      rw [show (p^2)^d = (p^d)^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm]]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos (Nat.pow_pos pos))

theorem force (hp : Nat.Prime p) (s : Signs n u) (o : Vanishes n k u)
    (l : n+p ≤ c*p^a) (eq : a*(p-1) = k+d)
    (expo : 2*d*t ≤ r*(p-1)) (low : (c^2)^t * p^r < (p-1)^t) : p ∣ n := by
  by_contra hn
  have e : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  exact not_lt_of_ge (obstruction hp s o hn)
    (strict hp.pos eq (round_gap hp.pos e expo low) l)

end Shortest.Edge
