import SignReserve.Code
import SignReserve.Exterior

namespace SignReserve
open Finset Polynomial
variable {r n q d : ℕ}

def applyLayout (w : ℕ → ℤ) (V : ℕ → ZV r) (d q : ℕ)
    (D : DetFn r) (P : InnerFn d q n) (E : OuterFn r)
    (A : Fin r → Fin n) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r) : ℕ → ℤ :=
  let T := prepare w d q B A
  let U := range n \ (T.mask ∪ B)
  let x := net V B p a
  let e := rounded E V U x
  let v := half (net V U e x)
  fill B T.mask p e (emit T (code w d q D P V A v))

def ready (w : ℕ → ℤ) (V : ℕ → ZV r) (d q : ℕ)
    (size : r ≤ n) (D : DetFn r) (B : Finset ℕ) :=
  makeLayout w d q B size (volumeScore D V)

/-- End-to-end finite procedure relative to the three indicated exact primitives.
It returns the sign at each site. Only the first n values are specified. -/
def run (w : ℕ → ℤ) (V : ℕ → ZV r) (d q : ℕ)
    (size : r ≤ n) (D : DetFn r) (P : InnerFn d q n) (E : OuterFn r)
    (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r) :=
  applyLayout w V d q D P E (chooseBasis d size (volumeScore D V)) B p a

variable {L G : ℤ[X]} {D : DetFn G.natDegree} {P : InnerFn d q n}
    {E : OuterFn G.natDegree} {A : Fin G.natDegree → Fin n} {B : Finset ℕ}
    {p : ℕ → ℤ} {a : ZV G.natDegree}

theorem applyLayout_ok (h : Signed L d) (g : GcdOf L d G) (s : Scale d G.natDegree q n)
    (bs : B ⊆ range n) (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cd : IsDet D) (hp : IsFloor P) (ho : IsOuter E) (b : Spanner (column G) A)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n a)
    (ext : Box (column G) (range n \ ((prepare L.coeff d q B A).mask ∪ B)) 1
      (toR (net (column G) B p a))) :
    let T := prepare L.coeff d q B A
    let U := range n \ (T.mask ∪ B)
    let w := applyLayout L.coeff (column G) d q D P E A B p a
    Output (column G) n B p a w ∧
      ∀ i ∈ U, w i = rounded E (column G) U (net (column G) B p a) i := by
  intro T U w
  have work := prepared_works h g s bs long b
  obtain ⟨he,eq,light⟩ := work.universal.outer_step work.sites bs work.avoid ho bits odd ext
  obtain ⟨hf,sum⟩ := emit_code g h s cd hp b long light
  exact fill_ok work.sites bs work.avoid bits he hf (sum.trans eq.symm)

theorem chosen_spanner (h : Signed L d) (g : GcdOf L d G) (cd : IsDet D)
    (size : G.natDegree ≤ n) :
    Spanner (column G) (chooseBasis d size (volumeScore D (column G))) := by
  rw [funext (cd.score (column G))]
  exact search g h size

/-- The mask is fixed even before selecting either LP solver. -/
theorem ready_ok (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (cd : IsDet D) (size : G.natDegree ≤ n) :
    Works (column G) d n (J d q n) B (ready L.coeff (column G) d q size D B).mask :=
  prepared_works h g (scale_of h g pr lo hi long) bs long (chosen_spanner h g cd size)

theorem run_ok (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cd : IsDet D) (hp : IsFloor P) (ho : IsOuter E) (size : G.natDegree ≤ n)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n a)
    (input : Box (column G) (range n \ ((ready L.coeff (column G) d q size D B).mask ∪ B)) 1
      (toR (net (column G) B p a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) :
    let U := range n \ ((ready L.coeff (column G) d q size D B).mask ∪ B)
    let w := run L.coeff (column G) d q size D P E B p a
    Output (column G) n B p a w ∧
      ∀ i ∈ U, w i = rounded E (column G) U (net (column G) B p a) i :=
  applyLayout_ok h g (scale_of h g pr lo hi long) bs long cd hp ho (chosen_spanner h g cd size)
    bits odd (input.elim id ((ready_ok h g pr lo hi bs long cd size).exterior p bits a))

end SignReserve
