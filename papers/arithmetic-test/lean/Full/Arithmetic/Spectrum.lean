import Arithmetic.Endpoint
import Arithmetic.Pad

/-! The distinct frequencies in a cyclotomic list, with one column at
one and one for each individual conjugate of each order on the list. -/
namespace Arithmetic
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

def nodes (s : Finset ℕ) := (insert 1 s).biUnion fun d => primitiveRoots d ℂ

def nodeCap (m k d : ℕ) := if d = 1 then k-1 else mult m k d

variable {m k d : ℕ} {s : Finset ℕ} {z : ℂ}

theorem mem_nodes : z ∈ nodes s ↔ ∃ d ∈ insert 1 s, 0 < d ∧ IsPrimitiveRoot z d := by
  rw [nodes,mem_biUnion]
  constructor
  · rintro ⟨d,hd,hz⟩
    have h : 0 < d := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,primitiveRoots_zero] at hz
      simp at hz
    exact ⟨d,hd,h,(mem_primitiveRoots h).mp hz⟩
  · rintro ⟨d,hd,h,hz⟩
    exact ⟨d,hd,(mem_primitiveRoots h).mpr hz⟩

theorem node_root (hz : z ∈ nodes s) :
    orderOf z ∈ insert 1 s ∧ 0 < orderOf z ∧ IsPrimitiveRoot z (orderOf z) := by
  obtain ⟨d,hd,h,hz⟩ := mem_nodes.mp hz
  rw [← hz.eq_orderOf]
  exact ⟨hd,h,hz⟩

theorem node_unit (hz : z ∈ nodes s) : ‖z‖ = 1 :=
  (node_root hz).2.2.norm'_eq_one (node_root hz).2.1.ne'

def family (m k : ℕ) (s : Finset ℕ) : Margin.Family ↥(nodes s) where
  phase := Subtype.val
  unit i := node_unit i.property
  cap i := nodeCap m k (orderOf i.val)

def invNode (s : Finset ℕ) (i : ↥(nodes s)) : ↥(nodes s) :=
  ⟨i.val⁻¹,mem_nodes.mpr ⟨_,(node_root i.property).1,(node_root i.property).2.1,
    (node_root i.property).2.2.inv⟩⟩

def invNodes (s : Finset ℕ) : Equiv.Perm ↥(nodes s) where
  toFun := invNode s
  invFun := invNode s
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

theorem family_closed (m k : ℕ) (s : Finset ℕ) :
    Margin.Readback.Closed (family m k s) (invNodes s) := by
  constructor
  · exact fun i => unit_inverse (node_unit i.property)
  · intro i
    change nodeCap m k (orderOf i.val⁻¹) = nodeCap m k (orderOf i.val)
    rw [← (node_root i.property).2.2.inv.eq_orderOf]

theorem family_spectrum (hm : Room m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    Spectrum (family m k s) (m^14) := by
  have hg := hm.1
  have h0 : 0 < m := by omega
  have h5 : 0 < m^5 := pow_pos h0 _
  have ht : insert 1 s ⊆ Icc 1 (m^5) :=
    insert_subset (mem_Icc.mpr ⟨le_rfl,h5⟩) (size_sub hg hm.2.1 hk hs)
  refine ⟨pow_pos h0 _,?_,?_,Subtype.val_injective,?_⟩
  · rw [Fintype.card_coe]
    have hcard : (insert 1 s).card ≤ m^5 := by simpa [Nat.card_Icc] using card_le_card ht
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (m^5) ?_).trans ?_)
    · intro d hd
      rw [Complex.card_primitiveRoots]
      exact (Nat.totient_le d).trans (mem_Icc.mp (ht hd)).2
    · rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hcard).trans (by
        rw [← pow_add]; exact Nat.pow_le_pow_right h0 (by decide))
  · intro i
    refine le_trans (b := k) ?_ ((hk.trans (cap_size (by omega))).trans
      (Nat.pow_le_pow_right h0 (by decide)))
    simp only [family,nodeCap]
    split
    · omega
    · apply mult_le
  · intro i
    obtain ⟨d,hd,_,hz⟩ := mem_nodes.mp i.property
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hd)
    exact ⟨d,mem_Icc.mpr ⟨hl,hu.trans (Nat.pow_le_pow_right h0 (by decide))⟩,hz⟩

end
end Arithmetic
