import LocalXII.TotalBounds

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Backend Circuit
variable {n d k D w r s b t u v a q i : ℕ} {e : Entry} {l : Book} {x y : Data} {mode : Option ℤ}
    {L G T P : ℤ[X]} {A δ : ℝ} {oracle : ℕ → Vec G} {m : ℕ → ℕ} {U : ℕ → ℤ} {W : ℕ → ℝ}
def block (w n i : ℕ) (mode : Option ℤ) := ask w n i mode 1 - ask w n i mode 0

theorem block_le (calls : Usage L G d w n D mode x oracle) (hi : i < n) :
    block w n i mode ≤ 2*w :=
  (calls refQuery refDet refQuery_exact refDet_exact _ hi).2.2.1

def Measured (D n u v : ℕ) (mode : Option ℤ) (x : Data) :=
  Reduced n D x ∧
  ∃ q, StoredQ D n mode x u v q ∧
    ∀ e ∈ x.logs, ∃ h : Small D e,
      (∀ j ∈ Icc 1 D, e.g j ≤ D) ∧
      0 < soundTotal q n e * weightTotal D n e ∧
      soundTotal q n e * weightTotal D n e ≤ 2^(v+stepBits D n) ∧
      ∀ P (c : Circle D P) (w : ℕ),
      let sp := (mem_Icc.mp h.mem).1
      let f := network (B:=Residue P) sp (slot e) D n w
      Gates f (phaseBudget e.s D n (slot e)) ∧
      take c.monic (f (pins (rep P) e.s (slot e) D n e.g (driveTerm D e)) ()) =
        front (P.map toReal) e D n w ∧
      ∀ I : Finset (Band (slot e) D),
        Precise c.monic (soundTotal q n e * weightTotal D n e) (prefixBits u D n)
          (∑ z ∈ I, portion P sp (slot e) D n w e.g (driveTerm D e) z)

theorem measured (red : Reduced n D x) (h : StoredQ D n mode x u v q)
    (long : 100*D^7 ≤ n) : Measured D n u v mode x := by
  refine ⟨red,q,h,fun e he => ?_⟩
  have sm := red.small.2 e he
  obtain ⟨p,b⟩ := band_budget sm long h.pos h.budget
  refine ⟨sm,fun j hj => (single_le_sum (f:=e.g) (fun _ _ => Nat.zero_le _) hj).trans sm.mass,
    p,b,fun P c w => ?_⟩
  obtain ⟨a,r⟩ := projected c sm long w
  exact ⟨a,r,load_bounds c long sm (h.bytes.entries.all _ he) (h.den.args _ he) w⟩

theorem Measured.work (h : Measured D n u v mode x) (l : r ≤ D) (w : ℕ) :
    Resources.work D n r w x.logs ≤ page D n w :=
  work_le h.1.small l _ _

end Resources

end
end LocalXII
