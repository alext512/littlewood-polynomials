import Arithmetic.Oscillating

/-! Period identities used by both the analytic correction and the complement obstruction. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {R : Type} {n t d e : ℕ} {u : ℕ → R} {z : ℂ}

theorem cyclic (h : Function.Periodic u t) (hd : t ∣ n) : Function.Periodic u n := by
  obtain ⟨a,rfl⟩ := hd
  rw [mul_comm]
  exact h.nat_mul a

theorem cycle_mod (h : Function.Periodic u t) (j : ℕ) : u (j%t) = u j := by
  have he := cyclic h (dvd_mul_right t (j/t)) (j%t)
  rw [Nat.mod_add_div] at he
  exact he.symm

theorem cycle_shift [AddCommGroup R] (h : Function.Periodic u t) (d : ℕ) :
    ∑ i ∈ range t, u (i+d) = ∑ i ∈ range t, u i := by
  have he := sum_range_add u t d
  rw [add_comm t,sum_range_add u d t] at he
  simp only [add_comm t,show ∀ x, u (x+t) = u x from h,add_comm d] at he
  exact add_left_cancel (he.trans (add_comm _ _))

theorem blocks [AddCommMonoid R] (f : ℕ → R) (n t : ℕ) :
    ∑ i ∈ range (n*t), f i =
      ∑ j ∈ range n, ∑ i ∈ range t, f (j*t+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,Finset.sum_range_succ]

theorem cycle_sum [AddCommMonoid R] (h : Function.Periodic u t) (m : ℕ) :
    ∑ i ∈ range (t*m), u i = m • ∑ i ∈ range t, u i := by
  rw [mul_comm t,blocks]
  have hx (j i : ℕ) : u (j*t+i) = u i := by rw [add_comm]; exact h.nat_mul j i
  simp only [hx,sum_const,card_range]

theorem cycle_full [Semiring R] (h : Function.Periodic u t) (ht : 0 < t) (hd : t ∣ n) :
    ∑ i ∈ range n, u i = (↑(n/t:ℕ):R) * ∑ i ∈ range t, u i := by
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ ht,cycle_sum h,nsmul_eq_mul]

theorem cycle_prefix [AddCommGroup R] (h : Function.Periodic u t)
    (hu : ∑ i ∈ range t, u i = 0) (n : ℕ) :
    ∑ i ∈ range n, u i = ∑ i ∈ range (n%t), u i := by
  conv_lhs => rw [← Nat.mod_add_div n t,sum_range_add]
  have he : ∑ i ∈ range (t*(n/t)), u (n%t+i) = 0 := by
    simp only [add_comm (n%t),cycle_shift (cyclic h (dvd_mul_right t (n/t))) (n%t),
      cycle_sum h,hu,smul_zero]
  rw [he,add_zero]

theorem cycles_pow (hz : z^d = 1) : Function.Periodic (fun i : ℕ => z^i) d := by
  intro i
  simp only [pow_add,hz,mul_one]

theorem cycle_phase {a : ℕ → ℂ} (ha : Function.Periodic a t) (hz : z^d = 1)
    (ht : t ∣ n) (hd : d ∣ n) (he : z^t ≠ 1) :
    ∑ i ∈ range n, a i * z^i = 0 := by
  have hu : Function.Periodic (fun i : ℕ => a i * z^i) n :=
    (cyclic ha ht).mul (cyclic (cycles_pow hz) hd)
  have hh := cycle_shift hu t
  simp only [show ∀ i, a (i+t) = a i from ha,pow_add,← mul_assoc,← sum_mul] at hh
  exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,hh,sub_self] :
    (∑ i ∈ range n, a i * z^i) * (z^t-1) = 0)).resolve_right (sub_ne_zero.mpr he)

theorem cycle_geom (hz : z^d = 1) (hd : d ∣ n) (he : z ≠ 1) :
    ∑ i ∈ range n, z^i = 0 := by
  simpa only [one_mul] using cycle_phase (a:=fun _ => 1) (fun _ => rfl) hz (one_dvd n) hd
    (by simpa only [pow_one] using he)

end
end XII
