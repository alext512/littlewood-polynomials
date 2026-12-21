import Sw.Blade

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L b x : ℕ}

theorem sample_periodic (p : Repeats q c) (back : Bool) (x b i : ℕ)
    (fit : back = true → (i+q)*b ≤ x) :
    act (delta q) (c ∘ sampleAt back x b) i = 0 := by
  rw [act_delta,sub_eq_zero]
  cases back
  · simp only [Function.comp_apply,sampleAt,Bool.false_eq_true,if_false,Nat.add_mul,←Nat.add_assoc]
    rw [Nat.mul_comm q b,p.mult]
  · have h := fit rfl
    change c (x-(i+q)*b) = c (x-i*b)
    have e : x-i*b = (x-(i+q)*b)+b*q := by
      rw [Nat.mul_comm b q,Nat.add_mul]
      rw [Nat.add_mul] at h
      omega
    rw [e,p.mult]

theorem sample_mixed (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (h : Cut k q L A) (back : Bool) (x b : ℕ)
    (fit : back = true → A.natDegree*b ≤ x) :
    ∃ z : ℤ, act A (u ∘ sampleAt back x b) 0 = (z:ℝ) := by
  let s := sampleAt back x b
  have kill : act A (c ∘ s) 0 = 0 := by
    refine act_factor (n:=A.natDegree+1) h.cycle h.top.ne_zero ?_ (by omega)
    intro i hi
    exact sample_periodic p back x b i fun hb => by
      have pq : 0 < q := by
        by_contra! e
        have := h.cycle
        rw [show q=0 by omega,delta,pow_zero,sub_self,zero_dvd_iff] at this
        exact h.top.ne_zero this
      rw [delta_degree pq] at hi
      exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)).trans (fit hb)
  have f' : Plain k (u - c - liftZ g) := by rw [sub_right_comm]; exact f
  obtain ⟨z,hz⟩ := sample_integral f' h.order back x b fit
  change act A ((u ∘ s) - (c ∘ s)) 0 = _ at hz
  rw [act_minus,Pi.sub_apply,kill,sub_zero] at hz
  exact ⟨z,hz⟩

theorem nearest {y t : ℝ} (m : |y| ≤ 1/2) (z : ∃ v : ℤ, y+t = (v:ℝ)) :
    |y| ≤ |t| := by
  by_contra! bad
  have h := int_vanish z ((abs_add_le ..).trans_lt (by linarith : |y| + |t| < 1))
  rw [eq_neg_of_add_eq_zero_left h,abs_neg] at bad
  exact lt_irrefl _ bad

theorem local_tail (m : |u 0| ≤ 1/2) (h : Cut k q L A)
    (z : ∃ v : ℤ, act A u 0 = (v:ℝ)) :
    |u 0| ≤ |∑ i ∈ range L, (A.coeff (i+1):ℝ)*u (i+1)| := by
  obtain ⟨v,hv⟩ := z
  rw [act_range A u _ (lt_trans h.width (Nat.lt_succ_self _)),sum_range_succ'] at hv
  simp only [zero_add] at hv
  have p := nearest (y:=(A.coeff 0:ℝ)*u 0)
    (t:=∑ i ∈ range L, (A.coeff (i+1):ℝ)*u (i+1)) (by
      rcases h.unit with eq|eq <;> simpa [eq] using m) ⟨v,by rw [add_comm]; exact hv⟩
  rcases h.unit with eq|eq <;> simpa [eq] using p

end
end Shortest.Frequency
