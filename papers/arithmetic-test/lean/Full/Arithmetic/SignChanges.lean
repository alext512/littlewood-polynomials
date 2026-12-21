import Arithmetic.Progression

/-! Resolve all ties by the positive sign. A small positive offset
preserves the signs at every nonzero sample and avoids sampled roots.
Each change then supplies a root in a different open interval. -/
namespace Arithmetic.Body
open Finset Polynomial
open scoped Classical
noncomputable section

variable {n d J k r : ℕ} {A : Fin n → Vector d} {f : Bits n}

def changes (J r : ℕ) (f : Bits n) : Finset ℕ :=
  (range n).filter fun t => ∃ j j' : Fin n,
    j.val = r + J*t ∧ j'.val = j.val + J ∧ f j ≠ f j'

theorem mem_changes (hJ : 0 < J) (t : ℕ) :
    t ∈ changes J r f ↔ ∃ j j' : Fin n,
      j.val = r + J*t ∧ j'.val = j.val + J ∧ f j ≠ f j' := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr ?_,h⟩⟩
  obtain ⟨j,_,hj,_⟩ := h
  have := Nat.le_mul_of_pos_left t hJ
  omega

def Simple (J k : ℕ) (f : Bits n) : Prop := ∀ r < J, (changes J r f).card ≤ k

def favorite (L : Form d) (A : Fin n → Vector d) : Bits n :=
  fun j => decide (0 ≤ L (A j))

def vertex (c : ℝ) (f : Bits n) : Vector n := fun j => if f j then c else -c

theorem favorite_iff (L : Form d) (A : Fin n → Vector d) (j : Fin n) :
    favorite L A j = true ↔ 0 ≤ L (A j) := decide_eq_true_iff

theorem favorite_vertex (L : Form d) (A : Fin n → Vector d) (c : ℝ) :
    vertex c (favorite L A) = optimum L A c := by
  ext j
  simp [vertex,optimum,favorite_iff]

theorem offset (P : ℝ[X]) (n : ℕ) :
    ∃ Q : ℝ[X], Q ≠ 0 ∧ Q.natDegree = P.natDegree ∧
      ∀ t : ℕ, t ≤ n →
        (0 ≤ P.eval (t:ℝ) → 0 < Q.eval (t:ℝ)) ∧
        (P.eval (t:ℝ) < 0 → Q.eval (t:ℝ) < 0) := by
  let s := (range (n+1)).filter fun t : ℕ => P.eval (t:ℝ) < 0
  have e : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, P.eval (t:ℝ) + δ < 0 := by
    by_cases h : s.Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun t => P.eval (t:ℝ)) h
      have hh := (mem_filter.mp hj).2
      exact ⟨-P.eval (j:ℝ) / 2,by linarith,fun t ht => by linarith [hmax t ht]⟩
    · exact ⟨1,one_pos,fun _ ht => (h ⟨_,ht⟩).elim⟩
  obtain ⟨δ,hδ,he⟩ := e
  have sign : ∀ t : ℕ, t ≤ n →
      (0 ≤ P.eval (t:ℝ) → 0 < (P+C δ).eval (t:ℝ)) ∧
      (P.eval (t:ℝ) < 0 → (P+C δ).eval (t:ℝ) < 0) := by
    intro t ht
    rw [eval_add,eval_C]
    exact ⟨fun h => add_pos_of_nonneg_of_pos h hδ,
      fun h => he t (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr ht),h⟩)⟩
  refine ⟨P+C δ,?_,natDegree_add_C,sign⟩
  intro h
  have hx := sign 0 (Nat.zero_le n)
  rw [h,eval_zero] at hx
  rcases le_or_gt 0 (P.eval ((0:ℕ):ℝ)) with h0|h0
  · exact lt_irrefl _ (hx.1 h0)
  · exact lt_irrefl _ (hx.2 h0)

theorem change_bound (P : ℝ[X])
    (h : ∀ (j : Fin n) (t : ℕ), j.val = r+J*t → (f j = true ↔ 0 ≤ P.eval (t:ℝ))) :
    (changes J r f).card ≤ P.natDegree := by
  obtain ⟨Q,hQ,hdeg,hs⟩ := offset P n
  have he : ∀ (j : Fin n) (t : ℕ), t ≤ n → j.val = r+J*t →
      (f j = true → 0 < Q.eval (t:ℝ)) ∧ (f j = false → Q.eval (t:ℝ) < 0) := by
    intro j t ht hj
    exact ⟨fun hf => (hs _ ht).1 ((h _ _ hj).mp hf),fun hf => (hs _ ht).2
      (lt_of_not_ge fun hg => Bool.false_ne_true (hf.symm.trans ((h _ _ hj).mpr hg)))⟩
  refine le_trans ?_ ((Multiset.toFinset_card_le Q.roots).trans
    ((Polynomial.card_roots' Q).trans_eq hdeg))
  apply card_le_card_of_surjOn (fun x : ℝ => ⌊x⌋₊)
  intro t ht
  obtain ⟨ht,j,j',hj,hj',hf⟩ := mem_filter.mp ht
  have ht' := mem_range.mp ht
  have ha := he j t ht'.le hj
  have hb := he j' (t+1) ht' (by rw [hj',hj,mul_add,mul_one,add_assoc])
  have hle : (t:ℝ) ≤ ((t+1:ℕ):ℝ) := by norm_num
  have hz : (0:ℝ) ∈ (fun x => Q.eval x) '' Set.Ioo (t:ℝ) ((t+1:ℕ):ℝ) := by
    cases ea : f j <;> cases eb : f j'
    · exact (hf (ea.trans eb.symm)).elim
    · exact intermediate_value_Ioo hle Q.continuous.continuousOn ⟨ha.2 ea,hb.1 eb⟩
    · exact intermediate_value_Ioo' hle Q.continuous.continuousOn ⟨hb.2 eb,ha.1 ea⟩
    · exact (hf (ea.trans eb.symm)).elim
  obtain ⟨x,hx,h0⟩ := hz
  exact ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0),
    Nat.floor_eq_on_Ico t x ⟨hx.1.le,by simpa only [Nat.cast_add,Nat.cast_one] using hx.2⟩⟩

theorem Along.simple (h : Along A J k) (L : Form d) : Simple J k (favorite L A) := by
  intro r _
  obtain ⟨P,hP,he⟩ := h L r
  exact (change_bound P (fun j t hj => by rw [favorite_iff,he j t hj])).trans hP

end
end Arithmetic.Body
