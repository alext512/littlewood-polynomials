import LocalXII.Solver
import LocalXII.TheoremD
import LocalXII.NormalizeE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

open Spec
def initial (L : ℤ[X]) :=
  (insert (L.natDegree+1) L.support).min' ⟨_,mem_insert_self ..⟩

theorem initial_spec {Q : ℤ[X]} {i : ℕ} (e : L = X^i * Q) (low : Q.coeff 0 ≠ 0) :
    initial L = i := by
  have keep : i ∈ L.support := mem_support_iff.mpr (by
    have he : L.coeff (0+i) = Q.coeff 0 := by rw [e,coeff_X_pow_mul]
    rw [zero_add] at he
    exact he ▸ low)
  have bd := le_natDegree_of_mem_supp i keep
  have le : initial L ≤ i := min'_le _ i (mem_insert_of_mem keep)
  have ge : i ≤ initial L := by
    have mem : initial L ∈ insert (L.natDegree+1) L.support := min'_mem _ _
    rcases mem_insert.mp mem with z|z
    · omega
    · exact le_of_not_gt fun gt => (mem_support_iff.mp z) (X_pow_dvd_iff.mp (by rw [e]; exact dvd_mul_right _ _ : X^i ∣ L) _ gt)
  exact le_antisymm le ge

def normal (L : ℤ[X]) :=
  let i := initial L
  let Q := L /ₘ (X^i)
  if Q.coeff 0 = 1 then Q else -Q

theorem normal_spec (p : Relation L (k+1)) :
    (∃ i : ℕ, L = X^i*normal L ∨ L = -(X^i*normal L)) ∧ Signed (normal L) (normal L).natDegree ∧
      (normal L).natDegree ≤ L.natDegree ∧ (X-1:ℤ[X])^(k+1) ∣ normal L := by
  obtain ⟨i,R,e,live,hr,le⟩ := p.trim
  have u : L /ₘ X^i = R := by rw [e,mul_divByMonic_cancel_left _ (monic_X_pow _)]
  simp only [normal,initial_spec e live,u]
  have high : 0 < R.natDegree := (Nat.succ_pos k).trans_le (length_min hr)
  have endzero : R.eval 1 = 0 := by
    have h := (at_one_dvd _ _).mp hr.order 0 (Nat.succ_pos _)
    rwa [taylor_coeff_zero] at h
  rcases (hr.small 0).resolve_left live with c|c
  · rw [if_pos c]
    exact ⟨⟨i,Or.inl e⟩,⟨high,rfl,c,endzero,hr.small⟩,le,hr.order⟩
  · rw [if_neg (by omega)]
    refine ⟨⟨i,Or.inr (by simp [e])⟩,⟨by simpa,rfl,by simp [c],by simp [endzero],?_⟩,
      by simpa,dvd_neg.mpr hr.order⟩
    intro j
    rcases hr.small j with z|z|z <;> simp [z]

end Direct

end
end LocalXII
