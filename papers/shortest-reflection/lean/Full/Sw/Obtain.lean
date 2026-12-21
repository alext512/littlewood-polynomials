import Sw.BasicTable

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n k G r D R : ℕ} {u w : Seq ℝ}
  {g : Seq ℤ} {bad : Finset ℕ} {A S : ℤ[X]}

theorem even_vanishing (l : A.natDegree < n) (p : Parity n A)
    (d : (X-1)^k ∣ A) (f : Plain k (u - liftZ g))
    (h : ∑ i ∈ range n, w i*u i = ∑ i ∈ range n, (A.coeff i:ℝ)*u i) :
    ∃ z : ℤ, (∑ i ∈ range n, w i*u i) - ∑ i ∈ range n, (g i:ℝ) = 2*z := by
  have t := act_kill (show delta 1 ^ k ∣ A by simpa [delta] using d) f
  have e := congrFun (sub_eq_zero.mp ((act_minus A u (liftZ g)).symm.trans t)) 0
  rw [act_range A u 0 l,act_range A (liftZ g) 0 l] at e
  simp only [zero_add,liftZ] at e
  rw [h,e]
  exact p.sum g

theorem plain_test (t : Survey s k n G) (a : Aligned s k n w A)
    (b : Available n w bad) (l : A.natDegree < n) (p : Parity n A)
    (d : (X-1)^k ∣ A) :
    Biased.Test (naturalTable n k) (first n w) (rounds n k (n^(k+1))) := by
  have bd : Biased.bounded (first n w) := fun i => b.bd _ i.isLt
  refine ⟨power_budget t.length_two k,bd,?_,?_⟩
  · intro j i
    rw [residual_eq]
    exact nearest_bound j i.val
  intro j
  rw [residual_eq]
  intro e
  have ek := t.degree
  have price := e.trans (cost_test (by omega) (by omega) n)
  have f : energyAt n w (remainder j) ≤ 2*gross n := by
    rw [energyAt,←Fin.sum_univ_eq_sum_range]
    exact price.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (lg_pos n)) (by norm_num))
  have pure : Plain k (remainder j - liftZ (offsets j) - 0) := by
    rw [sub_zero]; exact phase_plain _
  obtain ⟨small,matchA⟩ := t.realize a b one_pos (one_dvd _)
    (show Repeats 1 0 from fun _ => rfl) pure (fun i _ => nearest_bound j i) f
  refine t.tested bd price (fun i => Or.inl (small i.val i.isLt)) ?_
  have eq := even_vanishing l p d (phase_plain j) matchA
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at eq
  exact eq

theorem plain_signs (t : Survey s k n G) (a : Matched s k n D R S)
    (pd : 0 < D) (pr : (R:ℝ)/D ≤ 9998/10000) :
    ∃ f, Reflection.Signs n f ∧ Reflection.Vanishes n k f := by
  have b := Available.empty (n:=n) (w:=a.bias) (fun i _ => (a.bias_bound pd i).trans pr)
  have d : (X-1)^k ∣ a.A := (dvd_mul_right _ _).trans a.initial
  have u := plain_test t a.alignment b a.lenA a.odd d
  obtain ⟨x,h,_⟩ := Biased.support (modulus_two t.length_two k) t.first u
  exact ⟨decode x,signs_decode x,zero_decode h⟩

end
end Shortest.Frequency
