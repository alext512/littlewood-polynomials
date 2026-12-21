import Sw.PoleBack

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}


variable {c r : Family}

def wholeSum (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) (j : ℤ) :=
  ∑ e ∈ s, ∑ w ∈ primitiveRoots e ℂ, w^j*∑ i ∈ range (μ e), c e w i * (j:ℂ)^i

theorem term_restrict (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) (j : ℕ) :
    wholeSum s μ c j = expansion s μ c j := by
  simp only [term_eq,termSum,wholeSum,zpow_natCast,Int.cast_natCast]

theorem across_at (pos : ∀ i ∈ s, 0 < i)
    (μ : ℕ → ℕ) (c : Family) (x : ℤ) :
    (fun j : ℕ => wholeSum s μ c (x+j)) = across s μ c x := by
  funext j
  simp only [wholeSum,across,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,negativeWave,
    Int.cast_add,Int.cast_natCast]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => sum_congr rfl fun i _ => ?_
  have zn := ((mem_primitiveRoots (pos _ he)).mp hz).ne_zero (pos _ he).ne'
  rw [zpow_add₀ zn,zpow_natCast]
  ring

theorem paired_extend (t : Expansion L k q n G μ a u c r) (x : ℤ) :
    let V := wholeSum (orders L) μ c
    let W := wholeSum (orders L) μ r
    ∃ B : ℤ[X], (fun j : ℕ => V (x+j)) = act B u ∧
              (fun j : ℕ => W (x+j)) = act B a := by
  intro V W
  have pos : ∀ d ∈ orders L, 0 < d := fun _ h => (orders_mem.mp h).1
  obtain ⟨B,hB⟩ := across_operator pos μ x
  exact ⟨B,(across_at pos μ c x).trans ((hB c).trans (congrArg (act B) t.offset)),
    (across_at pos μ r x).trans ((hB r).trans (congrArg (act B) t.phased))⟩

theorem global_20_74 (t : Expansion L k q n G μ a u c r)
    (whole : Integral u) :
    let V := wholeSum (orders L) μ c
    let W := wholeSum (orders L) μ r
    (∀ i : ℕ, V i = u i ∧ W i = a i) ∧ (∀ x, ∃ y : ℤ, V x = y) ∧
    ∀ x : ℤ, ∀ P Q : ℤ[X], act P a = act Q u →
      act P (fun j : ℕ => W (x+j)) = act Q (fun j : ℕ => V (x+j)) := by
  intro V W
  refine ⟨fun i => ⟨(term_restrict _ _ _ _).trans (congrFun t.offset _),
    (term_restrict _ _ _ _).trans (congrFun t.phased _)⟩,?_,?_⟩
  · intro x
    obtain ⟨B,h,_⟩ := paired_extend t x
    have e := whole.op B
    rw [←h] at e
    simpa [V] using e 0
  intro x P Q e
  obtain ⟨B,h,b⟩ := paired_extend t x
  unfold V W
  rw [b,h,act_swap P,act_swap Q,e]

end Poles

end
end Shortest.Frequency
