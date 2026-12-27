import Symmetry.Shift

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A bound on the action at every translate. Cancellation in a
determinant is exploited before taking absolute values. -/

structure Budget (A : ℤ[X]) (c : ℝ) : Prop where
  pos : 0 ≤ c
  estimate : ∀ {M : ℝ} {u : Seq ℝ}, 0 ≤ M → (∀ j, |u j| ≤ M) → ∀ i, |act A u i| ≤ c*M

namespace Budget

variable {A B : ℤ[X]} {c d M : ℝ} {u : Seq ℝ}

theorem mono (a : Budget A c) (h : c ≤ d) : Budget A d :=
  ⟨a.pos.trans h,fun hm e j => (a.estimate hm e j).trans (mul_le_mul_of_nonneg_right h hm)⟩

theorem mul (a : Budget A c) (b : Budget B d) : Budget (A*B) (c*d) := by
  refine ⟨mul_nonneg a.pos b.pos,?_⟩
  intro m f hm e i
  rw [act_mul,mul_assoc]
  exact a.estimate (mul_nonneg b.pos hm) (b.estimate hm e) i

theorem sub (a : Budget A c) (b : Budget B d) : Budget (A-B) (c+d) := by
  refine ⟨add_nonneg a.pos b.pos,?_⟩
  intro m f hm e i
  rw [act_sub,Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (a.estimate hm e i) (b.estimate hm e i))

theorem one : Budget 1 1 :=
  ⟨by norm_num, fun _ e i => by rw [act_one,one_mul]; exact e i⟩

theorem coeff (z : ℤ) : Budget (C z) |(z:ℝ)| := by
  refine ⟨abs_nonneg _,?_⟩
  intro m f _ e i
  rw [act_C,abs_mul]
  exact mul_le_mul_of_nonneg_left (e i) (abs_nonneg _)

theorem power (e : ℕ) : Budget (X^e) 1 :=
  ⟨by norm_num, fun _ h _ => by rw [act_Xpow,one_mul]; exact h _⟩

theorem diff (e : ℕ) : Budget (delta e) 2 := by
  simpa [delta,one_add_one_eq_two] using (power e).sub one

theorem pow (a : Budget A c) (k : ℕ) : Budget (A^k) (c^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, Budget (f i) c)
    (hc : 0 ≤ c) : Budget (∑ i ∈ s, f i) (s.card*c) := by
  refine ⟨by positivity,?_⟩
  intro m g hm e i
  rw [act_sum,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, c*m := sum_le_sum fun j hj => (h j hj).estimate hm e i
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

theorem unshift {e : ℕ} (a : Budget (X^e * A) c) : Budget A c := by
  refine ⟨a.pos,?_⟩
  intro m f hm g i
  let v : Seq ℝ := fun j => f (j-e)
  have p := a.estimate hm (u := v) (fun _ => g _) i
  rw [mul_comm,act_mul, show act (X^e) v = f by funext j; simp [act_Xpow,v]] at p
  exact p

theorem at_index (a : Budget A c) {i : ℕ} (hm : 0 ≤ M)
    (e : ∀ j ≤ A.natDegree, |u (i+j)| ≤ M) : |act A u i| ≤ c*M := by
  let v : Seq ℝ := fun j => if i ≤ j ∧ j ≤ i+A.natDegree then u j else 0
  have E : ∀ j, |v j| ≤ M := by
    intro j
    unfold v
    split
    · have h := e (j-i) (by omega)
      rwa [Nat.add_sub_of_le (by omega : i ≤ j)] at h
    · simpa using hm
  rw [act_congr (v := v) (by intro j hj; simp [v, hj])]
  exact a.estimate hm E i

end Budget

end

end Symmetry
