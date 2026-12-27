import LocalXII.NetWidths
import SignReserve.Grid

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
variable {v : ZV G.natDegree}
variable {V : ℕ → ZV r}
def base (V : ℕ → ZV r) (q u : ℕ) (z : ZV r) := ∑ i, z i • V (i.val*q^u)
def errorRow (V : ℕ → ZV r) (q u : ℕ) (e : RV r) :=
  ∑ i, e i • realCol V (i.val*q^u)

structure Point (V : ℕ → ZV r) (q u : ℕ) (v : ZV r) where
  z : ZV r
  e : RV r
  tight : ∀ i, |e i| ≤ 1/2
  eq : toR (base V q u z) + errorRow V q u e = toR v

theorem origin (g : GcdOf L d G) (v : ZV G.natDegree) :
    base (column G) q 0 v = v := by
  ext j
  simp only [base,sum_apply,Pi.smul_apply,smul_eq_mul,pow_zero,mul_one]
  simp [fun i : Fin G.natDegree => init_col g i.isLt j,Fin.val_inj]

theorem coordinates (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (qd : d < q) (u : ℕ) (v : ZV G.natDegree) :
    ∃ t : Point (column G) q u v, u = 0 → base (column G) q u t.z = v := by
  by_cases hu : u = 0
  · subst u
    exact ⟨⟨v,0,by simp,by simp [origin g,errorRow]⟩,fun _ => origin g v⟩
  obtain ⟨c,hc⟩ := basis_expansion (block_independent g h hq qd u 0) (toR v)
  let z : ZV G.natDegree := fun i => ⌊c i + 1/2⌋
  refine ⟨⟨z,fun i => c i - (z i : ℝ),?_,?_⟩,fun h => False.elim (hu h)⟩
  · intro j
    simp only [z]
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (c j + 1/2),Int.lt_floor_add_one (c j + 1/2)]
  · simp only [base,errorRow,realCol,toR_sum,toR_smul,sub_smul,sum_sub_distrib]
    rw [add_comm,sub_add_cancel]
    simpa only [realCol,block,grid,zero_add] using hc

end Sampling

end
end LocalXII
