import Sw.Alignment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {s : Frame} {n k G r D R : ℕ} {u U w : Seq ℝ}
  {g : Seq ℤ} {bad : Finset ℕ} {A S : ℤ[X]}

def energyAt (n : ℕ) (w u : Seq ℝ) :=
  ∑ i ∈ range n, Biased.variance (w i)*u i^2

structure Available (n : ℕ) (w : Seq ℝ) (bad : Finset ℕ) : Prop where
  bd : ∀ i < n, |w i| ≤ 1
  room : ∀ i < n, i ∉ bad → |w i| ≤ 9998/10000
  sub : bad ⊆ range n
  sparse : 32*(2^88)^3*bad.card ≤ n

theorem Available.empty (h : ∀ i < n, |w i| ≤ 9998/10000) : Available n w ∅ :=
  ⟨fun i hi => (h i hi).trans (by norm_num),fun i hi _ => h i hi,empty_subset _,by simp⟩

theorem Available.surplus_bound (h : Available n w bad)
    (e : energyAt n w u ≤ 2*gross n) : surplus n u bad ≤ account n := by
  have item (i : ℕ) (hi : i ∈ range n \ bad) :
      u i^2 ≤ 4096*(Biased.variance (w i)*u i^2) := by
    obtain ⟨l,r⟩ := mem_sdiff.mp hi
    have q := h.room i (mem_range.mp l) r
    have b := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs] at b
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by unfold Biased.variance; linarith only [b])
  have paid : (∑ i ∈ range n \ bad, Biased.variance (w i)*u i^2) ≤ energyAt n w u :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ =>
      mul_nonneg (Biased.var_nonneg (h.bd _ (mem_range.mp hi))) (sq_nonneg _)
  apply (sum_le_sum item).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (paid.trans e) (by norm_num : (0:ℝ) ≤ 4096)).trans
    (by unfold gross account; linarith [lg_pos n])

theorem Survey.realize (t : Survey s k n G) (a : Aligned s k n w A)
    (h : Available n w bad) {q : ℕ} {c : Seq ℝ} (pq : 0 < q) (dv : q ∣ s.Q)
    (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (e : energyAt n w u ≤ 2*gross n) :
    (∀ i < n, |u i| ≤ fine G n) ∧
    ∑ i ∈ range n, w i*u i = ∑ i ∈ range n, (A.coeff i:ℝ)*u i := by
  obtain ⟨small,U,eq,z⟩ := t.near pq dv p f near h.sub h.sparse (h.surplus_bound e)
  exact ⟨small,a.on_range eq z⟩

end
end Shortest.Frequency
