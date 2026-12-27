import SignReserve.Ships
import SignReserve.WindowCode
import SignReserve.Constructor

namespace SignReserve
open Finset Polynomial
variable {r n q d : ℕ}

abbrev InnerFn (d q n : ℕ) := FloorFn (width d q n) (Stencil d (width d q n))

/-- Each row is computed afresh from the original integer residual. -/
def rowCode (w : ℕ → ℤ) (d q : ℕ) (D : DetFn r) (P : InnerFn d q n)
    (V : ℕ → ZV r) (A : Fin r → Fin n) (v : ZV r)
    (u : Fin (depth d q n+1)) (a : Option (Fin r)) :=
  localCode w d (width d q n) D P V q u (origin d q A u a) (amount D V d q A v u a)

def code (w : ℕ → ℤ) (d q : ℕ) (D : DetFn r) (P : InnerFn d q n)
    (V : ℕ → ZV r) (A : Fin r → Fin n) (v : ZV r) (t : Slot d r q n) :=
  rowCode w d q D P V A v t.1 t.2.1 t.2.2

variable {L G : ℤ[X]} {D : DetFn G.natDegree} {P : InnerFn d q n}
    {A : Fin G.natDegree → Fin n} {v : ZV G.natDegree}

theorem code_ok (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    (cd : IsDet D) (hp : IsFloor P) (b : Spanner (column G) A)
    (light : Light (column G) n v) :
    let c := code L.coeff d q D P (column G) A v
    (∀ i, |c i| ≤ (copies d q n:ℤ)) ∧ ∑ t, c t • column G (site d q A t) = v := by
  intro c
  obtain ⟨t,bal,start,eq⟩ := ships g h s cd b light
  have byRow (u : Fin (depth d q n+1)) (a : Option (Fin G.natDegree)) :
      (∀ k, |c (u,a,k)| ≤ (C0 d q:ℤ)) ∧
        ∑ k, c (u,a,k) • column G (site d q A (u,a,k)) = pay t u a := by
    have rhs := amount_spec eq u a
    have ok := localCode_ok g h s cd hp u (origin d q A u a)
      (amount D (column G) d q A v u a) (by rw [rhs]; exact pay_window g h s t bal u a)
    exact ⟨ok.1,ok.2.trans rhs⟩
  refine ⟨fun i => (byRow i.1 i.2.1).1 i.2.2,?_⟩
  simp only [Fintype.sum_prod_type,fun u a => (byRow u a).2]
  rw [telescope,total,start,neg_neg]

theorem emit_code (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    (cd : IsDet D) (hp : IsFloor P) (b : Spanner (column G) A) {B : Finset ℕ}
    (long : 16*d^2*(J d q n + B.card + 1) ≤ n) (light : Light (column G) n v) :
    let T := prepare L.coeff d q B A
    let f := emit T (code L.coeff d q D P (column G) A v)
    (∀ i ∈ T.mask, Bit (f i)) ∧ ∑ i ∈ T.mask, f i • column G i = (2:ℤ) • v := by
  obtain ⟨cap,eq⟩ := code_ok g h s cd hp b light
  have out := (prepare_ok h g s long A).emit_ok cap
  exact ⟨out.1,out.2.trans (congrArg ((2:ℤ) • ·) eq)⟩

end SignReserve
