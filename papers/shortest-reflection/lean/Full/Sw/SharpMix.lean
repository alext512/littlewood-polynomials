import Sw.SharpCode

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
open Symmetry Rays
variable {N k q m n L r x t : ℕ} {u : ℕ → ℤ} {A : ℤ[X]}

theorem twin (p : 0 < N) (b : N < 2^m) (small : bits m k q < N) (hq : 0 < q) :
    ∃ f : ℕ → ℤ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧ (∃ i < N, f i ≠ 0) ∧
      Obstruction.Order N f k ∧ delta q ∣ Obstruction.polynomial N f := by
  classical
  have count : Fintype.card (Words m k q) < Fintype.card (Colour N) := by
    rw [words_count]
    simp only [Colour,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) small
  have no : ¬ Function.Injective (encode k q p b) := fun h =>
    (not_le_of_gt count) (Fintype.card_le_of_injective _ h)
  simp only [Function.Injective,not_forall,Classical.not_imp] at no
  obtain ⟨u,v,balance,ne⟩ := no
  have b1 := congrArg Prod.fst balance
  have b2 := congrArg Prod.snd balance
  refine ⟨diffWord u v,fun i => ?_,?_,?_,?_⟩
  · unfold diffWord
    have := bit_small u i
    have := bit_small v i
    omega
  · by_contra! h
    apply ne
    funext i
    apply Fin.ext
    have a := h i i.isLt
    simpa [diffWord,bit,i.isLt,sub_eq_zero] using a
  · intro j hj
    have e : readRow u j = readRow v j := congrArg Fin.val (congrFun b1 ⟨j,hj⟩)
    have h := congrArg (Nat.cast : ℕ → ℤ) e
    simpa only [Obstruction.moment,diffWord,sub_mul,sum_sub_distrib,sub_eq_zero,
      readRow,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using h

  · rw [delta,cycle_iff hq]
    intro i hi
    have e : block u q i = block v q i := congrArg Fin.val (congrFun b2 ⟨i,hi⟩)
    have h := congrArg (Nat.cast : ℕ → ℤ) e
    unfold block at h
    rw [Nat.cast_sum,Nat.cast_sum] at h
    simp only [Obstruction.polynomial,map_sum,read_term,diffWord]
    refine Eq.trans ?_ (sub_eq_zero.mpr h)
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp

end Short

end
end Shortest.Frequency
