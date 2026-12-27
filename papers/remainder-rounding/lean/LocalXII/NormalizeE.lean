import LocalXII.Survival

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
namespace Spec

variable {n k d D : ℕ} {mode : Option ℤ} {A : ℝ} {Q L : ℤ[X]}

structure Relation (L : ℤ[X]) (k : ℕ) : Prop where
  live : L ≠ 0
  small : ∀ i, L.coeff i = 0 ∨ L.coeff i = 1 ∨ L.coeff i = -1
  order : (X-1:ℤ[X])^k ∣ L

theorem length_min (p : Relation L k) : k ≤ L.natDegree := by
  have h := natDegree_le_of_dvd p.order p.live
  rwa [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one] at h

theorem Relation.trim (p : Relation L k) :
    ∃ (i : ℕ) (Q : ℤ[X]), L = X^i * Q ∧ Q.coeff 0 ≠ 0 ∧
      Relation Q k ∧ Q.natDegree ≤ L.natDegree := by
  classical
  have nz : ∃ i, L.coeff i ≠ 0 := by
    by_contra! h
    exact p.live (by ext i; simp [h])
  let i := Nat.find nz
  have div : X^i ∣ L := X_pow_dvd_iff.mpr fun j lt =>
    not_ne_iff.mp (Nat.find_min nz lt)
  obtain ⟨Q,h⟩ := div
  have imp (j : ℕ) : L.coeff (j+i) = Q.coeff j := by rw [h,coeff_X_pow_mul]
  have low : Q.coeff 0 ≠ 0 := by
    rw [← imp,zero_add]
    exact Nat.find_spec nz
  have cop : IsCoprime (X-1:ℤ[X]) X := ⟨-1,1,by ring⟩
  have ord := p.order
  rw [h] at ord
  exact ⟨i,Q,h,low,⟨fun z => low (by simp [z]),fun j => by
    rw [← imp]
    exact p.small _,cop.pow.dvd_of_dvd_mul_left ord⟩,
    natDegree_le_of_dvd ⟨X^i,by rw [h,mul_comm]⟩ p.live⟩

theorem Relation.normal (p : Relation L (k+1)) :
    ∃ (J : ℤ[X]) (i : ℕ), (L = X^i*J ∨ L = -(X^i*J)) ∧ Signed J J.natDegree ∧
      J.natDegree ≤ L.natDegree ∧ (X-1:ℤ[X])^(k+1) ∣ J := by
  obtain ⟨i,R,e,live,hr,le⟩ := p.trim
  have high : 0 < R.natDegree := (Nat.succ_pos k).trans_le (length_min hr)
  have endzero : R.eval 1 = 0 := by
    have h := (at_one_dvd _ _).mp hr.order 0 (Nat.succ_pos _)
    rwa [taylor_coeff_zero] at h
  rcases (hr.small 0).resolve_left live with c|c
  · exact ⟨R,i,Or.inl e,⟨high,rfl,c,endzero,hr.small⟩,le,hr.order⟩
  · refine ⟨-R,i,Or.inr (by simp [e]),⟨by simpa,rfl,by simp [c],by simp [endzero],?_⟩,
      by simpa,dvd_neg.mpr hr.order⟩
    intro j
    rcases hr.small j with z|z|z <;> simp [z]

end Spec

end
end LocalXII
