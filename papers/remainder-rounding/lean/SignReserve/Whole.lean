import SignReserve.Automatic
import SignReserve.Backend

namespace SignReserve
open Finset Polynomial
variable {d n q r : ℕ} {L G : ℤ[X]} {Q : Query} {D : DetZ} {B : Finset ℕ}

/-- A finite word. The degree, polynomial entries, interval data and opaque
arithmetic procedures suffice. G, r and q are not used in the code. -/
def word (Q : Query) (D : DetZ) (d n : ℕ) (l : Fin (d+1) → ℤ)
    (B : Finset ℕ) (p : Fin n → ℤ) (a : Fin r → ℤ) :=
  List.ofFn (fun i : Fin n => construct Q D d n l B (pad p) (pad a) i.val)

noncomputable section

/-- All backend choices satisfying the two exact specifications agree. -/
theorem same_word {P : Query} {T : DetZ} (cq : ExactQuery Q) (cd : ExactDet D)
    (cp : ExactQuery P) (ct : ExactDet T) :
    (fixedSites Q D = fixedSites P T) ∧ (∀ r, @word r Q D = @word r P T) := by
  rw [unique_query.unique cq cp,unique_det.unique cd ct]
  exact ⟨rfl,fun _ => rfl⟩

theorem corrector (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cq : ExactQuery Q) (cd : ExactDet D) :
    let S := fixedSites Q D d n (data L d) B
    Works (column G) d n (J d q n) B S ∧
    ∀ p : ℕ → ℤ, (∀ i ∈ B, Bit (p i)) → ∀ a, OddOn (column G) n a →
      (Box (column G) (range n \ (S ∪ B)) 1 (toR (net (column G) B p a)) ∨
        Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) →
      Output (column G) n B p a (construct Q D d n (data L d) B p (pad a)) ∧
      ∃ size : G.natDegree ≤ n,
        Certified L G d (firstPrime d) n size (D (Fin G.natDegree))
          (innerSolver Q D d (width d (firstPrime d) n))
          (outerSolver Q D G.natDegree) B p a ∧
        QuestionBounds L G d (firstPrime d) n size Q D B p a := by
  obtain ⟨prime,lower,below⟩ := firstPrime_spec pr lo hi
  have cmp := J_mono d n below
  have fits := (Nat.mul_le_mul_left (16*d^2)
    (Nat.add_le_add_right (Nat.add_le_add_right cmp B.card) 1)).trans long
  have size := (scale_of h g pr lo hi long).enough
  have ready0 := ready_ok h g prime lower (below.trans hi) bs fits (cd _) size
  have good := works_of_reserve h g bs long ready0.sites ready0.avoid
    (ready0.count.trans cmp) ready0.universal
  dsimp only
  rw [sites_eq h g pr lo cq cd size]
  refine ⟨good,fun p bits a odd input => ?_⟩
  have step := reduction h g prime lower (below.trans hi) bs fits cq cd size bits odd
    (.inl (input.elim id (good.exterior p bits a)))
  have read : (fun i : Fin G.natDegree => pad a i.val) = a := by
    funext j
    simp [pad]
  rw [construct_eq h g pr lo cq cd size,read]
  exact ⟨step.1,size,step.2⟩

/-- The mask precedes all targets and assignments. The list has the right
length, only signs, the required fixed entries and the exact coordinates. -/
theorem word_correct (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (cq : ExactQuery Q) (cd : ExactDet D)
    (p : Fin n → ℤ) (bits : ∀ i ∈ B, Bit (pad p i))
    (a : Fin G.natDegree → ℤ) (odd : OddOn (column G) n a)
    (input : Box (column G) (range n \ (fixedSites Q D d n (data L d) B ∪ B))
        1 (toR (net (column G) B (pad p) a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) :
    let w := word Q D d n (data L d) B p a
    w.length = n ∧ (∀ i < n, w[i]? = some 1 ∨ w[i]? = some (-1)) ∧
    (∀ i ∈ B, w[i]? = some (pad p i)) ∧
    ∀ j, ∑ i ∈ range n, (w[i]?.getD 0) * column G i j = a j := by
  intro w
  have hh := ((corrector h g pr lo hi bs long cq cd).2 (pad p) bits a odd input).1
  let f := construct Q D d n (data L d) B (pad p) (pad a)
  have read (i : ℕ) (hi : i < n) : w[i]? = some (f i) := by
    simp [w,word,f,hi]
  refine ⟨List.length_ofFn,fun i hi => ?_,fun i hi => ?_,fun j => ?_⟩
  · rw [read i hi]
    exact (hh.1 i (mem_range.mpr hi)).imp (congrArg some) (congrArg some)
  · exact (read _ (mem_range.mp (bs hi))).trans (congrArg some (hh.2.1 i hi))
  · have eq := congrFun hh.2.2 j
    rw [sum_apply] at eq
    refine Eq.trans (sum_congr rfl fun i hi => ?_) eq
    rw [read i (mem_range.mp hi)]
    rfl

end
end SignReserve
