import SignReserve.Certified

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Mathematical guarantees with no solver inputs. G is determined uniquely by
the signed polynomial. For fixed n the ordinary set can even precede q. -/
theorem theorem_one {L : ℤ[X]} {d : ℕ} (h : Signed L d) :
    ∃! G, GcdOf L d G ∧ 1 ≤ G.natDegree ∧ G.natDegree ≤ d ∧
      (∀ n : ℕ, ∃ S, ∀ q : ℕ, q.Prime → d < q → q ≤ 2*d →
        16*d^2*(J d q n + 1) ≤ n → Ordinary (column G) d n (J d q n) S) ∧
      (∀ (n : ℕ) (B : Finset ℕ), B ⊆ range n → ∃ S, ∀ q : ℕ,
        q.Prime → d < q → q ≤ 2*d → 16*d^2*(J d q n + B.card + 1) ≤ n →
        Works (column G) d n (J d q n) B S) := by
  obtain ⟨G,g,unique⟩ := h.gcd
  refine ⟨G,⟨g,(g.rank h).1,(g.rank h).2,fun n => ?_,fun _ _ => simultaneous h g⟩,
    fun _ e => unique _ e.1⟩
  obtain ⟨S,ok⟩ := simultaneous h g (empty_subset (range n))
  exact ⟨S,fun q pr lo hi long => (ok q pr lo hi (by simpa using long)).ordinary⟩

/-- Totality of the primitive interfaces, and one choice handling all unavailable
sets, assignments and targets. The size conclusions bound the operands of the primitive calls. -/
theorem finite_algorithm {L G : ℤ[X]} {d q n : ℕ} (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) :
    ∃ (D : DetFn G.natDegree) (P : InnerFn d q n) (E : OuterFn G.natDegree),
      IsDet D ∧ ShortFloor P ∧ ShortOuter E ∧
      ∀ B : Finset ℕ, B ⊆ range n → 16*d^2*(J d q n+B.card+1) ≤ n →
      ∃ size : G.natDegree ≤ n,
        let V := column G
        let S := (ready L.coeff V d q size D B).mask
        Works V d n (J d q n) B S ∧
        ∀ p : ℕ → ℤ, (∀ i ∈ B, Bit (p i)) → ∀ a, OddOn V n a →
        (Box V (range n \ (S ∪ B)) 1 (toR (net V B p a)) ∨
          Box V (range n) (allowance d n (J d q n) B.card) (toR a)) →
        Certified L G d q n size D P E B p a := by
  obtain ⟨D,P,E,cd,hp,ho⟩ := primitives G.natDegree d q n
  refine ⟨D,P,E,cd,hp,ho,fun B bs long => ?_⟩
  have size := (scale_of h g pr lo hi long).enough
  exact ⟨size,ready_ok h g pr lo hi bs long cd size,
    fun _ bits _ odd input => certified h g pr lo hi bs long cd hp ho size bits odd input⟩

end
end SignReserve
