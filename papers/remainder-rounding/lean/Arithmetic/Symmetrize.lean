import Arithmetic.FinishLift

/-! Symmetrize only after the corrections. A multiple of four times the
old modulus leaves room for integral averaging with unchanged parity. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R] {k l i : ℕ} {P Q : R[X]}

theorem turn_nat (k l : ℕ) (n : ℕ) (Q : R[X]) :
    turn k l ((n:R[X]) * Q) = (n:R[X]) * turn k l Q := by
  simpa only [C_eq_natCast] using turn_scale k l (n:R) Q

theorem turn_dvd [IsDomain R] (hp : P.reverse = C ((-1:R)^k) * P)
    (hQ : Q.natDegree ≤ l) (hd : P ∣ Q) (i : ℕ) : P ∣ turn i l Q := by
  by_cases hn : Q = 0
  · simp [turn,hn]
  obtain ⟨A,rfl⟩ := hd
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hQ
  have he := reflect_mul P A (le_refl P.natDegree)
    (show A.natDegree ≤ l - P.natDegree by omega)
  rw [Nat.add_sub_of_le (by omega : P.natDegree ≤ l),← reverse,hp] at he
  rw [turn,he]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem eval_reflect_one (h : Q.natDegree ≤ l) : eval 1 (reflect l Q) = eval 1 Q := by
  letI : Invertible (1:R) := ⟨1,one_mul _,one_mul _⟩
  have he := eval₂_reflect_mul_pow (RingHom.id R) (1:R) l Q h
  simpa only [invOf_one,one_pow,mul_one] using he

theorem turn_extra (hQ : Q.natDegree ≤ l) (hd : (X-1)^k ∣ Q)
    (hr : ((X-1 : R[X])^k).reverse = C ((-1:R)^k) * (X-1)^k)
    [IsDomain R] :
    (X-1)^(k+1) ∣ turn k l Q - Q := by
  by_cases hn : Q = 0
  · simp [turn,hn]
  obtain ⟨A,rfl⟩ := hd
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hQ
  have ha : A.natDegree ≤ l - ((X-1:R[X])^k).natDegree := by omega
  rw [turn_mul hr (by omega) ha,← mul_sub,pow_succ]
  apply mul_dvd_mul_left
  rw [← C_1,dvd_iff_isRoot,IsRoot,C_1,eval_sub,eval_reflect_one ha,sub_self]

theorem reverse_first (k : ℕ) :
    ((X-1 : ℤ[X])^k).reverse = C ((-1:ℤ)^k) * (X-1)^k := by
  have h : revHom (X-1) = -(X-1) := by simpa [revHom] using reverse_difference 1
  change revHom _ = _
  rw [_root_.map_pow,h,_root_.map_pow,map_neg,map_one,neg_eq_neg_one_mul (X-1 : ℤ[X]),mul_pow]

theorem monic_dvd_twice {P Q : ℤ[X]} (hp : P.Monic) (h : P ∣ 2*Q) : P ∣ Q := by
  rw [← modByMonic_eq_zero_iff_dvd hp,← _root_.map_ofNat C 2,C_mul',smul_modByMonic,
    smul_eq_C_mul,_root_.map_ofNat] at h
  rw [← modByMonic_eq_zero_iff_dvd hp]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

variable {H H₀ D V G : ℤ[X]} {n : ℕ}

theorem average_exact (hH : H.natDegree ≤ l) (hd : (X-1)^k ∣ H)
    (he : ¬(X-1)^(k+1) ∣ H) (h : 2*D = H + turn k l H) :
    ¬ (X-1)^(k+1) ∣ D := by
  intro hi
  have hx : (X-1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  apply he
  apply monic_dvd_twice (hx.pow _)
  have he' := dvd_sub (dvd_mul_of_dvd_right hi 2) (turn_extra hH hd (reverse_first k))
  convert he' using 1
  rw [h]; ring

theorem average_four {P : ℤ[X]} (hp : P.reverse = C ((-1:ℤ)^k) * P)
    (h₀ : H₀.natDegree ≤ l) (hH : H.natDegree ≤ l) (hr : turn k l H₀ = H₀)
    (hd : 4*P ∣ H-H₀) :
    ∃ D : ℤ[X], 2*D = H + turn k l H ∧ 2*P ∣ D-H₀ := by
  obtain ⟨A,hA⟩ := hd
  have hz : (P*A).natDegree ≤ l := by
    by_cases hz : P*A = 0
    · simp [hz]
    have hq := (natDegree_sub_le H H₀).trans (max_le hH h₀)
    rw [hA,mul_assoc,natDegree_mul (by norm_num : (4:ℤ[X]) ≠ 0) hz,natDegree_ofNat,zero_add] at hq
    exact hq
  obtain ⟨B,hB⟩ := turn_dvd hp hz (dvd_mul_right P A) k
  refine ⟨H₀ + 2*P*(A+B),?_,by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  have he := congrArg (turn k l) hA
  rw [turn_sub,hr,mul_assoc,show (4:ℤ[X]) = ((4:ℕ):ℤ[X]) by norm_num,
    turn_nat,hB] at he
  push_cast at he
  linear_combination -hA - he

theorem average_le (hH : H.natDegree ≤ l) (h : 2*D = H + turn k l H) : D.natDegree ≤ l := by
  by_cases hz : D = 0
  · simp [hz]
  have hh := (natDegree_add_le _ _).trans (max_le hH (turn_le k hH))
  rwa [← h,natDegree_mul (by norm_num : (2:ℤ[X]) ≠ 0) hz,natDegree_ofNat,zero_add] at hh

theorem average_fixed (h : 2*D = H + turn k l H) : turn k l D = D := by
  apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
  rw [h]
  have he := congrArg (turn k l) h
  rw [show (2:ℤ[X]) = ((2:ℕ):ℤ[X]) by norm_num,turn_nat,turn_add,turn_turn,add_comm] at he
  simpa using he

end
end Arithmetic
