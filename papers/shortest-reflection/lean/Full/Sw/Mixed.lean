import Sw.Blade

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L b n : ℕ} {H : ℝ}

theorem mixed_zero (f : Plain k (u - liftZ g - c)) (p : Repeats q c)
    (ord : delta 1 ^ k ∣ A) (cy : delta q ∣ A) :
    act A u = liftZ (act A g) := by
  have h := act_kill ord f
  rw [act_minus,act_kill cy (repeats_iff.mp p),sub_zero,act_minus,sub_eq_zero] at h
  exact h.trans (act_cast _ _)

theorem cycle_dilated (cy : delta q ∣ A) (b : ℕ) : delta q ∣ A.comp (X^b) := by
  obtain ⟨R,rfl⟩ := cy
  rw [mul_comp,delta,sub_comp,pow_comp,one_comp,X_comp,←pow_mul]
  exact dvd_mul_of_dvd_left (delta_dvd (dvd_mul_left q b)) _

theorem finite_zero (f : Plain k (u - liftZ g - c)) (p : Repeats q c)
    (s : Cut k q L A) (small : ∀ i < n, |u i| ≤ H) (pos : 0 ≤ H) (slack : L*H < 1)
    (b i : ℕ) (len : i+(A.comp (X^b)).natDegree < n) :
    act (A.comp (X^b)) g i = 0 := by
  have v := ((budget_dilated s.budget b).at_index (i:=i) (u:=u) pos
    (by intro j hj; apply small; omega)).trans_lt slack
  rw [mixed_zero f p (order_dilated s.order b) (cycle_dilated s.cycle b)] at v
  have e := int_vanish (r:=liftZ (act (A.comp (X^b)) g) i) ⟨_,rfl⟩ v
  unfold liftZ at e
  exact_mod_cast e

theorem mixed_tests (s : Cut k q L A)
    (p : Repeats q c) (f : Plain k (u - liftZ g - c)) (small : ∀ i < n, |u i| ≤ H)
    (pc : 0 ≤ H) (slack : L*H < 1) (wide : L*(L+1)+L ≤ n) :
    ∃ U : Seq ℝ, ∃ G : Seq ℤ,
      (∀ i < n, U i = u i) ∧ (∀ i < n, G i = g i) ∧ Plain k (U - liftZ G - c) ∧
        ∀ b : ℕ, 0 < b → b ≤ L+1 → act (A.comp (X^b)) U = 0 := by
  let G := prolong A n g
  have init : ∀ i, i+A.natDegree < n → act A g i = 0 := by
    simpa using finite_zero f p s small pc slack 1
  have eq : act A G = 0 := prolong_kill s.top init
  have eg : ∀ i < n, G i = g i := fun _ h => prolong_start _ h
  let U := u - liftZ g + liftZ G
  have fp : Plain k (U - liftZ G - c) := by unfold U; rwa [add_sub_cancel_right]
  refine ⟨U,G,?_,eg,fp,?_⟩
  · intro j hj
    simp [U,liftZ,eg j hj]
  intro b _ lb
  let P := A.comp (X^b)
  have w : P.natDegree ≤ L*(L+1) := by
    unfold P
    rw [natDegree_comp,natDegree_X_pow]
    exact Nat.mul_le_mul s.width.le lb
  have on := finite_zero f p s small pc slack b
  have zz : act P G = 0 := by
    apply fill s.top
    · rw [act_swap,eq,act_nil]
    intro i hi
    have h : i+P.natDegree < n := by have := s.width; omega
    rw [act_agree eg h,on i h]
  rw [mixed_zero fp p (order_dilated s.order b) (cycle_dilated s.cycle b),zz]
  funext i
  simp [liftZ]

end
end Shortest.Frequency
