import SignReserve.Span
import SignReserve.Tickets

namespace SignReserve
open Finset Polynomial
variable {L G : ℤ[X]} {d n q w : ℕ} {D : DetFn G.natDegree}

theorem shift_invariant (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (u a : ℕ) (z : ZV w) (b : Stencil d w → ℤ) :
    gridValue (column G) q u a (z - ∑ i, b i • stencil L.coeff d w i) =
      gridValue (column G) q u a z := by
  let V (i : Fin w) := column G (grid q u a i)
  have e : ∑ j : Fin w, (∑ i, b i • stencil L.coeff d w i) j • V j = 0 := by
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,mul_smul]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← Finset.smul_sum]
    exact (congrArg (b i • ·) (shift_zero h g pr lo u a i)).trans (smul_zero _)
  unfold gridValue
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib]
  exact sub_eq_self.mpr e

theorem localCode_ok (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    (cd : IsDet D) {P : FloorFn (width d q n) (Stencil d (width d q n))}
    (hp : IsFloor P) (u a : ℕ) (x : ZV G.natDegree)
    (rep : ∃ c : ZV (width d q n), (∀ i, |c i| ≤ (bound d (width d q n):ℤ)) ∧
      gridValue (column G) q u a c = x) :
    let y := localCode L.coeff d (width d q n) D P (column G) q u a x
    (∀ i, |y i| ≤ (C0 d q:ℤ)) ∧ gridValue (column G) q u a y = x := by
  intro y
  obtain ⟨c,cap,eq⟩ := rep
  have large : G.natDegree ≤ width d q n := by have := s.wide; omega
  have start := baseline_value g h cd s.prime s.large u a large eq
  have lp := feasible s.fits h g s.prime s.large u a (start.trans eq.symm) cap
  constructor
  · intro i
    have lim := shrink_cap hp (shift_small h) lp i
    rw [stencil_card] at lim
    exact lim.trans (Int.ofNat_le.mpr s.buffer)
  · exact (shift_invariant h g s.prime s.large u a _ _).trans start

end SignReserve
