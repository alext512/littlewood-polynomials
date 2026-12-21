import Sw.TintZero

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e : ℕ} {F G : ℤ[X]} {y : Word}

structure Represent (v : Tag) (F : ℤ[X]) (M : ℕ) : Prop where
  data : ∃ (y : Word) (c : ℕ), 0 < c ∧ Wraps (idx v) y ∧
    ZeroSum v.1 (v.1^v.2) y ∧ (∀ i, |y i| ≤ (c:ℤ)*M) ∧
    factor v ∣ poly (idx v) y - C (c:ℤ)*F

theorem poly_restore (lt : F.natDegree < d) :
    poly d (rolled d F.coeff) = F := by
  ext i
  rcases lt_or_ge i d with hi|hi
  · rw [Obstruction.polynomial_coeff d _ _ hi,rolled,Nat.mod_eq_of_lt hi]
  · have l : (poly d (rolled d F.coeff)).natDegree < d := poly_len (Nat.zero_lt_of_lt lt)
    rw [coeff_eq_zero_of_natDegree_lt (l.trans_le hi),coeff_eq_zero_of_natDegree_lt (lt.trans_le hi)]

theorem center_bound (m p : ℕ) (g : ∀ i, |y i| ≤ (n:ℤ)) (j : ℕ) :
    |center p m y j| ≤ (p:ℤ)*(↑(2*n:ℕ)) := by
  refine (abs_sub _ _).trans ?_
  have h : |block p m y j| ≤ (p:ℤ)*n := by
    refine le_trans (abs_sum_le_sum_abs ..) ?_
    exact (sum_le_sum (s:=range p) (fun i _ => g (j+m*i))).trans
      (by rw [sum_const,card_range,nsmul_eq_mul])
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)),Nat.cast_mul,Nat.cast_ofNat]
  exact (add_le_add (mul_le_mul_of_nonneg_left (g j) (by positivity : 0 ≤ (p:ℤ))) h).trans
    (by ring_nf; exact le_rfl)

theorem Represent.padded {v : Tag} (hp : Nat.Prime v.1) (lt : F.natDegree < idx v)
    (bound : ∀ i, |F.coeff i| ≤ (n:ℤ)) : Represent v F (2*n) := by
  let z := rolled (idx v) F.coeff
  let w := center v.1 (v.1^v.2) z
  have h := roll_period (idx v) F.coeff
  have g : Wraps (v.1*v.1^v.2) z := by rw [←pow_succ']; exact h
  have c := g.centered
  refine ⟨w,v.1,hp.pos,?_,c.2,center_bound _ _ (fun i => bound (i%idx v)),?_⟩
  · rw [idx,pow_succ']; exact c.1
  · have d := h.paid hp (rfl : idx v=v.1^(v.2+1))
    rwa [poly_restore lt] at d

theorem Represent.plain {v : Tag} (Y : Word) (pm : 0 < v.1)
    (g : ∀ j < v.1^v.2, ∑ i ∈ range v.1, Y (v.1^v.2*i+j) = 0)
    (b : ∀ i < idx v, |Y i| ≤ (n:ℤ)) : Represent v (poly (idx v) Y) n := by
  have w := roll_period (idx v) Y
  have u : ∀ i < idx v, rolled (idx v) Y i = Y i :=
    fun i hi => by rw [rolled,Nat.mod_eq_of_lt hi]
  have z : Wraps (v.1*v.1^v.2) (rolled (idx v) Y) := by rw [←pow_succ']; exact w
  refine ⟨rolled (idx v) Y,1,by decide,w,z.no_average ?_ (pow_pos pm _),?_,?_⟩
  · intro j hj
    refine Eq.trans (sum_congr rfl fun i hi => u _ ?_) (g j hj)
    have h := Nat.mul_le_mul_left (v.1^v.2) (mem_range.mp hi)
    rw [Nat.mul_succ] at h
    rw [idx,pow_succ]
    omega
  · intro i
    rw [Nat.cast_one,one_mul]
    exact b _ (Nat.mod_lt i (pow_pos pm _))
  · have e : poly (idx v) (rolled (idx v) Y) = poly (idx v) Y := by
      exact sum_congr rfl fun i hi => by rw [u i (mem_range.mp hi)]
    rw [e,Nat.cast_one,map_one,one_mul,sub_self]; exact dvd_zero _

end
end Shortest.Frequency
