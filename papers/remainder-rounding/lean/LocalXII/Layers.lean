import LocalXII.Schedule
import F167.Dilation

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m b g : ℕ → ℕ} {D n s k : ℕ}

theorem layer_size (D : ℕ) (g : ℕ → ℕ) :
    (layers D g).natDegree = ∑ t ∈ Icc 1 D, g t * t.totient := by
  rw [layers,natDegree_prod _ _ (fun t _ => ((cyclotomic.monic t ℤ).pow _).ne_zero)]
  simp only [natDegree_pow,natDegree_cyclotomic]

theorem layer_count (D : ℕ) (g : ℕ → ℕ) :
    ∑ t ∈ Icc 1 D, g t ≤ (layers D g).natDegree := by
  rw [layer_size]
  exact sum_le_sum fun _ ht => Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (mem_Icc.mp ht).1)

theorem layer_bound (hs : s ∈ Icc 1 D) (size : (layers D g).natDegree ≤ D) : g s ≤ D :=
  (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) hs).trans ((layer_count D g).trans size)

theorem layer_raise (hs : s ∈ Icc 1 D) (added : g s = b s + 1)
    (other : ∀ t ∈ Icc 1 D, t ≠ s → g t = b t) :
    layers D g = layers D b * cyclotomic s ℤ := by
  unfold layers
  rw [← mul_prod_erase _ (fun i => cyclotomic i ℤ^g i) hs,
    ← mul_prod_erase _ (fun i => cyclotomic i ℤ^b i) hs,added,pow_succ,
    mul_right_comm (cyclotomic s ℤ ^ b s) (cyclotomic s ℤ)]
  congr 2
  exact prod_congr rfl fun t ht => by rw [other t (mem_of_mem_erase ht) (mem_erase.mp ht).1]

theorem layer_one (hd : 1 ≤ D) (g : ℕ → ℕ) :
    (X-1)^g 1 ∣ layers D g := by
  rw [← cyclotomic_one]
  exact dvd_prod_of_mem (fun i => cyclotomic i ℤ^g i) (mem_Icc.mpr ⟨le_rfl,hd⟩)

theorem before_le (g : ℕ → ℕ) (s t : ℕ) : before g s t ≤ g t := by
  unfold before
  split <;> omega

theorem Finish.added (e : Finish m g D s) : g s = before g s s + 1 := by
  have := e.more
  simp only [before,if_true]
  omega

theorem Finish.layer (e : Finish m g D s) :
    layers D g = layers D (before g s) * cyclotomic s ℤ :=
  layer_raise e.mem e.added fun t _ ne => by simp [before,ne]

theorem Finish.measure (e : Finish m g D s) :
    (layers D g).natDegree = (layers D (before g s)).natDegree + s.totient := by
  rw [e.layer,natDegree_mul (layers_monic _ _).ne_zero (cyclotomic.monic _ ℤ).ne_zero,
    natDegree_cyclotomic]

theorem Finish.shrink (e : Finish m g D s) :
    (layers D (before g s)).natDegree < (layers D g).natDegree := by
  rw [e.measure]
  exact Nat.lt_add_of_pos_right (Nat.totient_pos.mpr (mem_Icc.mp e.mem).1)

theorem Finish.lift_rank (e : Finish m g D s) {R : ℤ[X]} (deg : R.natDegree < s.totient)
    (size : (layers D g).natDegree ≤ D) :
    (layers D (before g s) * R).natDegree < D := by
  rw [e.measure] at size
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le (Nat.add_lt_add_left deg _) size)

end
end LocalXII
