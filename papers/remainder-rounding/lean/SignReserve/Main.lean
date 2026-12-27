import SignReserve.Lift
import SignReserve.Slack

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- All conclusions for the same reserve. Prescriptions and targets are quantified last. -/
structure Works {r : ℕ} (V : ℕ → ZV r) (d n j : ℕ) (B S : Finset ℕ) : Prop where
  sites : S ⊆ range n
  avoid : Disjoint S B
  count : S.card ≤ j
  universal : Universal V n S
  exterior : ∀ (p : ℕ → ℤ), (∀ i ∈ B, Bit (p i)) → ∀ a : ZV r,
    Box V (range n) (allowance d n j B.card) (toR a) →
    Box V (range n \ (S ∪ B)) 1 (toR (a - ∑ i ∈ B, p i • V i))
  lift : ∀ (p : ℕ → ℤ), (∀ i ∈ B, Bit (p i)) → ∀ a : ZV r, OddOn V n a →
    Box V (range n \ (S ∪ B)) 1 (toR (a - ∑ i ∈ B, p i • V i)) → Realizes V n B p a

variable {L G : ℤ[X]} {d r q n j : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r}

theorem Works.full (w : Works V d n j B S)
    {p : ℕ → ℤ} (bits : ∀ i ∈ B, Bit (p i)) {a : ZV r} (odd : OddOn V n a)
    (box : Box V (range n) (allowance d n j B.card) (toR a)) : Realizes V n B p a :=
  w.lift p bits a odd (w.exterior p bits a box)

theorem works_of_reserve (h : Signed L d) (g : GcdOf L d G) (bs : B ⊆ range n)
    (long : 16*d^2*(j+B.card+1) ≤ n) (ss : S ⊆ range n) (dis : Disjoint S B)
    (count : S.card ≤ j) (u : Universal (column G) n S) : Works (column G) d n j B S :=
  ⟨ss,dis,count,u,
    fun _ bits _ full => exterior_of_full h g ss bs dis count long bits full,
    fun _ bits _ odd ext => u.lift ss bs dis bits odd ext⟩

/-- Theorem 1 with erasures. The declared set is fixed, its assigned signs are arbitrary. -/
theorem erasures (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n + B.card + 1) ≤ n) :
    ∃ S, Works (column G) d n (J d q n) B S := by
  obtain ⟨S,ss,dis,card,u⟩ := reserve h g (scale_of h g pr lo hi long) long
  exact ⟨S,works_of_reserve h g bs long ss dis card u⟩

def Ordinary (V : ℕ → ZV r) (d n j : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range n ∧ S.card ≤ j ∧ Universal V n S ∧
  ∀ a, (Box V (range n) (1-8*(d:ℝ)^2*j/n) (toR a) →
      Box V (range n \ S) 1 (toR a)) ∧
    (OddOn V n a → Box V (range n \ S) 1 (toR a) → SignedOn V (range n) a)

theorem Works.ordinary (w : Works V d n j ∅ S) : Ordinary V d n j S := by
  refine ⟨w.sites,w.count,w.universal,fun a => ⟨?_,?_⟩⟩
  · simpa [allowance] using w.exterior 0 (by simp) a
  · intro odd box
    exact (w.lift 0 (by simp) a odd (by simpa using box)).signed

/-- Theorem 1 for the stated q, with (1), (2), (3) and universal correction. -/
theorem ordinary (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (long : 16*d^2*(J d q n + 1) ≤ n) :
    ∃ S, Ordinary (column G) d n (J d q n) S := by
  obtain ⟨S,w⟩ := erasures h g pr lo hi (empty_subset (range n)) (by simpa using long)
  exact ⟨S,w.ordinary⟩

theorem J_mono {p : ℕ} (d n : ℕ) (le : p ≤ q) : J d p n ≤ J d q n := by
  have a : M d p ≤ M d q := Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _
  have b : C0 d p ≤ C0 d q := Nat.add_le_add_right (Nat.add_le_add_right a _) _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) a)

/-- The set may even be fixed before the choice of prime. -/
theorem simultaneous (h : Signed L d) (g : GcdOf L d G) (bs : B ⊆ range n) :
    ∃ S, ∀ q : ℕ, q.Prime → d < q → q ≤ 2*d →
      16*d^2*(J d q n+B.card+1) ≤ n → Works (column G) d n (J d q n) B S := by
  classical
  let ok (q : ℕ) := q.Prime ∧ d < q ∧ q ≤ 2*d ∧ 16*d^2*(J d q n+B.card+1) ≤ n
  by_cases ex : ∃ q, ok q
  · obtain ⟨prime,low,high,size⟩ := Nat.find_spec ex
    obtain ⟨S,w⟩ := erasures h g prime low high bs size
    refine ⟨S,fun q pr lo hi long => ?_⟩
    have least := Nat.find_min' ex (show ok q from ⟨pr,lo,hi,long⟩)
    exact works_of_reserve h g bs long w.sites w.avoid
      (w.count.trans (J_mono d n least)) w.universal
  · exact ⟨∅,fun q pr lo hi long => (ex ⟨q,pr,lo,hi,long⟩).elim⟩

end
end SignReserve
