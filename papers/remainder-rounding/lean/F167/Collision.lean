import F167.Dilation
import F167.Selection

/-! A collision on the first D columns suffices under the strict printed bound. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {D n r : ℕ} {S : ℤ[X]} {m : ℕ → ℕ}

theorem cap_dominates (hr : 1 ≤ r) (j : ℕ) :
    (1+2*j)^r ≤ capC r j := by
  rw [capC,mul_assoc,← mul_pow]
  exact (Nat.pow_le_pow_left (by omega : 1+2*j ≤ 2*(j+r)) r).trans
    (Nat.le_mul_of_pos_left _ hr)

theorem code_range (hr : 1 ≤ r) (D : ℕ) :
    (Icc (-(radius D r)) (radius D r)).card ≤ 1+2*(D+1)*capC r D := by
  have hh : 0 ≤ radius D r := by unfold radius; positivity
  have he := Int.card_Icc_of_le (a := -(radius D r)) (b := radius D r) (by linarith)
  apply (Nat.cast_le (α := ℤ)).mp
  rw [he,radius]
  push_cast
  have hx : (D:ℤ)*(1+2*(D:ℤ))^r ≤ ((D:ℤ)+1)*capC r D := by
    exact_mod_cast Nat.mul_le_mul (Nat.le_succ D) (cap_dominates hr D)
  linarith

theorem guarded_collision (hr : 1 ≤ S.natDegree) (hs : S.Monic) (hu : UnitRoots (S.map toC))
    (hc : (1+2*(D+1)*capC S.natDegree D)^S.natDegree < 2 ^ D) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ S ∣ Q ∧ ∀ i, |Q.coeff i| ≤ 1 := by
  let d := S.natDegree
  let I := Icc (-(radius D d)) (radius D d)
  let code : Bits D → Fin d → ↥I := fun f i =>
    ⟨(binary f %ₘ S).coeff i,mem_Icc.mpr (abs_le.mp (binary_bound hs hu f i))⟩
  have h : Fintype.card (Fin d → ↥I) < Fintype.card (Bits D) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool]
    exact (Nat.pow_le_pow_left (code_range hr D) d).trans_lt hc
  obtain ⟨f,g,hfg,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code h
  refine ⟨binary f - binary g, sub_ne_zero.mpr (fun e => hfg (binary_inj e)),?_,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le
      ((word_degree _ _).trans (Nat.sub_le _ _)) ((word_degree _ _).trans (Nat.sub_le _ _)))
  · apply rem_ext hs
    exact fun i => congrArg Subtype.val (congrFun heq i)
  · intro j
    rw [coeff_sub,binary_coeff,binary_coeff]
    rcases indicator_values f j with h|h <;> rcases indicator_values g j with h'|h' <;>
      rw [h,h'] <;> norm_num

theorem Guard.short (h : Guard m n D) :
    ∃ L, Tiny (base m) L D ∧ ∀ j, |L.coeff j| ≤ 1 := by
  obtain ⟨Q,hq,hw,hs,hc⟩ := guarded_collision h.positive h.monic h.unit_roots h.strict
  have hx : IsCoprime (base m) X := by rw [h.product]; exact layers_coprime _ _
  obtain ⟨L,hl,hd,hv,h0,ht⟩ := trim hx hq hw hs hc
  refine ⟨L,⟨hl,h0,hd,tiny_budget hd ht,?_⟩,ht⟩
  intro b
  rw [h.product] at hv ⊢
  exact (layers_expand h.mono D b).trans (map_dvd _ hv)

end
end F167
