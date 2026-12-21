import Sw.SharpMix
import Sw.Blade

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
open Symmetry Rays
variable {N k q m n L r x t : ℕ} {u : ℕ → ℤ} {A : ℤ[X]}

theorem reduceBoth (hq : 0 < q) (low : ∀ i, -1 ≤ u i ∧ u i ≤ 1)
    (ne : ∃ i < N, u i ≠ 0) (o : Obstruction.Order N u k)
    (cy : delta q ∣ Obstruction.polynomial N u) :
    ∃ B, Stencil k N B ∧ delta q ∣ B := by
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
  have pc : IsCoprime (delta q) X := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    exact ⟨-1,X^r,by rw [delta,pow_succ]; ring⟩
  have f : delta q ∣ B :=
    pc.pow_right.dvd_of_dvd_mul_left (show delta q ∣ X^t * B by rw [←hB]; exact cy)
  rcases top with top|top
  · exact ⟨B,⟨top,one,by omega,b,ord,height⟩,f⟩
  · refine ⟨-B,⟨?_,?_,?_,?_,dvd_neg.mpr ord,?_⟩,dvd_neg.mpr f⟩
    · rw [Monic,leadingCoeff_neg,top,neg_neg]
    · rw [coeff_neg]; omega
    · rw [natDegree_neg]; omega
    · have h := (Budget.coeff (-1)).mul b
      simpa using h
    · intro i; rw [coeff_neg]; have := height i; omega


theorem both (p : 0 < N) (b : N < 2^m) (small : bits m k q < N) (hq : 0 < q) :
    ∃ B, Stencil k N B ∧ delta q ∣ B := by
  obtain ⟨_,l,n,o,c⟩ := twin p b small hq
  exact reduceBoth hq l n o c

theorem paper_count : 1 + bits 89 1028812880431 923521 < 2^88 := by decide +kernel

theorem joint_blade (h : k ≤ 1028812880431) :
    ∃ B, Cut k 923521 (2^88) B ∧ ∀ i, -1 ≤ B.coeff i ∧ B.coeff i ≤ 1 := by
  obtain ⟨B,g,e⟩ := both (N:=2^88) (k:=1028812880431) (q:=923521)
    (by decide) (by decide : 2^88 < 2^89) (lt_of_le_of_lt (Nat.le_add_left _ _) paper_count) (by decide)
  refine ⟨B,⟨g.top,g.unit,g.width,g.budget,(pow_dvd_pow _ h).trans g.order,e,?_⟩,g.height⟩
  intro i
  have := g.height i
  omega

end Short

end
end Shortest.Frequency
