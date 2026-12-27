import SignReserve.FromData
import SignReserve.Ties

namespace SignReserve
open Finset Polynomial
variable {d n q r : ℕ} {L G : ℤ[X]} {Q : Query} {D : DetZ} {B : Finset ℕ}

/-- A separate entry point. The target here is the integral half-residual v.
Only the entries of the output function on the computed mask are used. -/
def patchSigns (Q : Query) (D : DetZ) (d n : ℕ) (l : Fin (d+1) → ℤ)
    (B : Finset ℕ) (v : ℕ → ℤ) : ℕ → ℤ :=
  let f := inputRow l
  let r := discover Q f d
  let V := columns (recoverLow Q D f d r)
  let t := firstPrime d
  if size : r ≤ n then
    let A := chooseBasis d size (volumeScore (D (Fin r)) V)
    emit (prepare f d t B A)
      (code f d t (D (Fin r)) (innerSolver Q D d (width d t n)) V A (fun i => v i.val))
  else fun _ => 1

theorem patch_exact (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cq : ExactQuery Q) (cd : ExactDet D) {v : ZV G.natDegree}
    (light : Light (column G) n v) :
    let S := fixedSites Q D d n (data L d) B
    let f := patchSigns Q D d n (data L d) B (pad v)
    (∀ i ∈ S, Bit (f i)) ∧ ∑ i ∈ S, f i • column G i = (2:ℤ) • v := by
  obtain ⟨prime,lower,below⟩ := firstPrime_spec pr lo hi
  have cmp := J_mono d n below
  have fits := (Nat.mul_le_mul_left (16*d^2)
    (Nat.add_le_add_right (Nat.add_le_add_right cmp B.card) 1)).trans long
  have s := scale_of h g prime lower (below.trans hi) fits
  have det : IsDet (D (Fin G.natDegree)) := cd _
  have read : (fun i : Fin G.natDegree => pad v i.val) = v := by
    funext j
    simp [pad]
  dsimp only [patchSigns]
  rw [sites_eq h g pr lo cq cd s.enough,inputRow_eq h,discover_exact h g pr lo cq,
    low_exact h g pr lo cq cd,columns_exact h g,dif_pos s.enough,read]
  exact emit_code g h s det (inner_exact cq cd d _).valid
    (chosen_spanner h g det s.enough) fits light

/-- Apply the computed patch to any exterior signing passing the half-residual
test. Every prescribed and every chosen exterior sign is kept. -/
theorem patch_keep (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (cq : ExactQuery Q) (cd : ExactDet D)
    {p e : ℕ → ℤ} {a v : ZV G.natDegree} (bits : ∀ i ∈ B, Bit (p i)) :
    let S := fixedSites Q D d n (data L d) B
    let E := range n \ (S ∪ B)
    let f := fill B S p e (patchSigns Q D d n (data L d) B (pad v))
    (∀ i ∈ E, Bit (e i)) → net (column G) E e (net (column G) B p a) = (2:ℤ) • v →
    Light (column G) n v → Output (column G) n B p a f ∧ ∀ i ∈ E, f i = e i := by
  intro S E f be eq light
  have w := (corrector h g pr lo hi bs long cq cd).1
  obtain ⟨valid,total⟩ := patch_exact h g pr lo hi long cq cd light
  exact fill_ok w.sites bs w.avoid bits be valid (total.trans eq.symm)

end SignReserve
