import SignReserve.SmallPoint
import SignReserve.Strips

namespace SignReserve
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] {m b : ℕ} {A : ι → ZV m} {y : ZV m}

def augmented (A : ι → ZV m) (b : ℕ) : ι ⊕ Fin m → ZV m
  | .inl i => A i
  | .inr i => fun j => if i = j then b else 0

def boundedRows (ι : Type) (m : ℕ) : Finset (ι ⊕ Fin m) :=
  univ.map (Function.Embedding.inr)

omit [Fintype ι] in
theorem bounded_iff (i : ι ⊕ Fin m) :
    i ∈ boundedRows ι m ↔ ∃ j, Sum.inr j = i := by
  classical
  simp [boundedRows]

theorem augmented_row (A : ι → ZV m) (b : ℕ) (u : ι ⊕ Fin m → ℝ) (j : Fin m) :
    productRow (augmented A b) u j =
      (∑ i, u (Sum.inl i) * (A i j:ℝ)) + u (Sum.inr j)*b := by
  simp [productRow,Fintype.sum_sum_type,augmented,mul_ite]

theorem strip_augment (h : ∃ f, stripPoint A y b f) :
    ∃ z, Mixed (boundedRows ι m) (augmented A b) y z := by
  obtain ⟨f,h⟩ := h
  let c (j) := (y j:ℝ) - ∑ i, f i * (A i j:ℝ)
  let u (j) := c j / (b:ℝ)
  have bound (j) : |u j| ≤ 1 ∧ u j * (b:ℝ) = c j := by
    have le : |c j| ≤ b := h j
    by_cases zero : b = 0
    · have eq : c j = 0 := by simpa [zero] using le
      simp [u,zero,eq]
    · have pos : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      unfold u
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul,div_mul_cancel₀ _ pos.ne']
      exact ⟨le,rfl⟩
  refine ⟨Sum.elim f u,⟨fun i hi => ?_,fun j => ?_⟩⟩
  · obtain ⟨j,rfl⟩ := (bounded_iff i).mp hi
    exact (bound j).1
  · rw [augmented_row]
    simp only [Sum.elim_inl,Sum.elim_inr,(bound j).2]
    unfold c
    abel

theorem strip_project {z : ι ⊕ Fin m → ℝ}
    (h : Mixed (boundedRows ι m) (augmented A b) y z) :
    stripPoint A y b (fun i => z (.inl i)) := by
  intro j
  have eq := h.2 j
  rw [augmented_row] at eq
  have cap := h.1 (Sum.inr j) ((bounded_iff _).mpr ⟨j,rfl⟩)
  rw [← eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (b:ℝ) from Nat.cast_nonneg b)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg b) cap

theorem small_inner (feas : ∃ x, stripPoint A y b x) :
    ∃ x, stripPoint A y b x ∧
      ∀ k : ℕ, (∀ i j, |A i j| ≤ 2^k) → (∀ j, |y j| ≤ 2^k) → (b:ℤ) ≤ 2^k →
      Short (pointBits (Fintype.card ι + m) m k) x := by
  classical
  obtain ⟨z,ok,_,sm⟩ := small_point (strip_augment feas)
  refine ⟨_,strip_project ok,fun k a h c => ?_⟩
  have cap (i : ι ⊕ Fin m) (j) : |augmented A b i j| ≤ 2^k := by
    cases i with
    | inl i => exact a i j
    | inr i =>
      simp only [augmented]
      split
      · rwa [abs_of_nonneg (Int.natCast_nonneg b)]
      · rw [abs_zero]; positivity
  have t := (sm k cap h).reindex Sum.inl
  rw [Fintype.card_sum,Fintype.card_fin] at t
  exact t

end
end SignReserve
