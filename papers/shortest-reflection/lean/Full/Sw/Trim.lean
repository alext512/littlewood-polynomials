import Sw.Collision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

structure Stencil (k N : ℕ) (A : ℤ[X]) : Prop where
  top : Monic A
  unit : A.coeff 0 = 1 ∨ A.coeff 0 = -1
  width : A.natDegree < N
  budget : Budget A N
  order : delta 1 ^ k ∣ A
  height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1

variable {N k m : ℕ} {u : ℕ → ℤ}

theorem wt (low : ∀ i, -1 ≤ u i ∧ u i ≤ 1) :
    Budget (Obstruction.polynomial N u) N := by
  have g : ∀ i ∈ range N, Budget (C (u i)*X^i) 1 := by
    intro i _
    apply ((Budget.coeff _).mul (Budget.power i)).mono
    rw [mul_one]
    exact abs_le.mpr (by exact_mod_cast low i)
  simpa only [Obstruction.polynomial,card_range,mul_one] using Budget.sum (range N)
    (fun i => C (u i)*X^i) g (by norm_num)

theorem poly_len (hn : 0 < N) : (Obstruction.polynomial N u).natDegree < N := by
  unfold Obstruction.polynomial
  apply lt_of_le_of_lt _ (Nat.sub_lt hn (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,natDegree_X_pow]
  have := mem_range.mp hi
  omega

theorem trim (low : ∀ i, -1 ≤ u i ∧ u i ≤ 1)
    (ne : ∃ i < N, u i ≠ 0) (o : Obstruction.Order N u k) :
    ∃ B, Stencil k N B := by
  let A := Obstruction.polynomial N u
  obtain ⟨i,hi,hu⟩ := ne
  have c := Obstruction.polynomial_coeff N u
  have nz : A ≠ 0 := by
    intro e
    have := c i hi
    rw [← show A = Obstruction.polynomial N u from rfl,e,coeff_zero] at this
    exact hu this.symm
  have h : ∃ i, A.coeff i ≠ 0 := ⟨i,by rw [c i hi]; exact hu⟩
  let t := Nat.find h
  have d : X^t ∣ A := X_pow_dvd_iff.mpr fun _ e => not_not.mp (Nat.find_min h e)
  obtain ⟨B,hB⟩ := d
  have bn := right_ne_zero_of_mul (hB ▸ nz : X^t*B ≠ 0)
  have size : B.natDegree + t < N := by
    have lt : A.natDegree < N := poly_len (by omega)
    rw [hB,natDegree_mul (by simp) bn,natDegree_X_pow] at lt
    omega
  have bnd (j) (hj : j ≤ B.natDegree) : B.coeff j ≠ 0 → B.coeff j = 1 ∨ B.coeff j = -1 := by
    intro e
    have p : A.coeff (j+t) = u (j+t) := c _ (by omega)
    rw [hB,coeff_X_pow_mul] at p
    have := low (j+t)
    omega
  have height (j) : -1 ≤ B.coeff j ∧ B.coeff j ≤ 1 := by
    by_cases h : j ≤ B.natDegree
    · have := bnd j h
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      decide
  have top : B.leadingCoeff = 1 ∨ B.leadingCoeff = -1 :=
    bnd _ le_rfl (leadingCoeff_ne_zero.mpr bn)
  have one := bnd 0 (Nat.zero_le _) (by
    have e : A.coeff (0+t) ≠ 0 := by rw [zero_add]; exact Nat.find_spec h
    rwa [hB,coeff_X_pow_mul] at e)
  have b : Budget B N := Budget.unshift (e:=t) (hB ▸ (wt (N:=N) low : Budget A N))
  have p : IsCoprime (delta 1) X := ⟨-1,1,by unfold delta; ring⟩
  have dv : delta 1 ^ k ∣ X^t * B := by rw [←hB]; simpa [delta,A] using o.dvd
  have ord := p.pow.dvd_of_dvd_mul_left dv
  rcases top with top|top
  · exact ⟨B,top,one,by omega,b,ord,height⟩
  · refine ⟨-B,?_,?_,?_,?_,dvd_neg.mpr ord,?_⟩
    · rw [Monic,leadingCoeff_neg,top,neg_neg]
    · rw [coeff_neg]; omega
    · rw [natDegree_neg]; omega
    · have h := (Budget.coeff (-1)).mul b
      simpa using h
    · intro i; rw [coeff_neg]; have := height i; omega

theorem stencil (eq : N = 2^m) (small : (m*k+1)*k < N) : ∃ A, Stencil k N A := by
  obtain ⟨_,l,n,o⟩ := collide eq small
  exact trim l n o

end
end Shortest.Frequency
