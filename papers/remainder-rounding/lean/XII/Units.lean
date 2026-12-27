import XII.Bills
import Arithmetic.PowerScalar
import Arithmetic.CycloNorm

/-! Different-base factors at Q have integral unit representatives, including every larger neighbor. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- Unit in the integral cyclotomic quotient, with explicit polynomial inverse. -/
def UnitAt (d : ℕ) (V : ℤ[X]) : Prop :=
  ∃ U : ℤ[X], cyclotomic d ℤ ∣ V*U-1

variable {Q t D p a j : ℕ} {H G V U : ℤ[X]} {z : ℂ} {m : ℕ → ℕ}

theorem UnitAt.one (Q : ℕ) : UnitAt Q 1 := ⟨1,by simp⟩

theorem UnitAt.mul (h : UnitAt Q V) (hu : UnitAt Q U) : UnitAt Q (V*U) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := hu
  refine ⟨A*B,?_⟩
  convert dvd_add (dvd_mul_of_dvd_left hA (U*B)) hB using 1
  ring

theorem UnitAt.prod {ι : Type} (s : Finset ι) (V : ι → ℤ[X])
    (h : ∀ i ∈ s, UnitAt Q (V i)) : UnitAt Q (∏ i ∈ s, V i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one Q
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem UnitAt.nonzero (h : UnitAt Q V) (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) :
    aeval z V ≠ 0 := by
  obtain ⟨B,hB⟩ := h
  have he := (cyclo_dvd_iff hq hz _).mp hB
  rw [_root_.map_sub,_root_.map_mul,map_one,sub_eq_zero] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem associate_unit (hq : 0 < Q) (hz : IsPrimitiveRoot z Q)
    (hu : AssociatedAt z (aeval z H) (aeval z G)) (hg : aeval z G ≠ 0) :
    ∃ V, UnitAt Q V ∧ ∀ w : ℂ, IsPrimitiveRoot w Q → aeval w (H*V) = aeval w G := by
  obtain ⟨A,B,hA,hB⟩ := hu
  have hh : aeval z H ≠ 0 := left_ne_zero_of_mul (hA.trans_ne hg)
  refine ⟨A,⟨B,(cyclo_dvd_iff hq hz _).mpr ?_⟩,?_⟩
  · rw [_root_.map_sub,_root_.map_mul,map_one,sub_eq_zero]
    apply mul_left_cancel₀ hh
    rw [← mul_assoc,hA,hB,mul_one]
  intro w hw
  rw [← sub_eq_zero,← _root_.map_sub,← cyclo_dvd_iff hq hw,cyclo_dvd_iff hq hz,
    _root_.map_sub,_root_.map_mul,hA,sub_self]

theorem higher_multiple (hp : p.Prime) (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) (j : ℕ) :
    ∃ U : ℤ[X], aeval z (cyclotomic (Q*p^j) ℤ) = (p:ℂ)*aeval z U := by
  obtain ⟨U,hU⟩ := cyclo_multiple hp Q j
  refine ⟨U,?_⟩
  have he := congrArg (aeval z) (modByMonic_add_div (cyclotomic (Q*p^j) ℤ)
    (cyclotomic.monic Q ℤ))
  rw [hU,_root_.map_add,_root_.map_mul,_root_.map_mul,aeval_C,
    (cyclo_dvd_iff hq hz _).mp dvd_rfl,zero_mul,add_zero] at he
  simpa using he.symm

theorem outer_multiple (hq : 0 < Q) (ht : 0 < t) (hd : ¬t ∣ Q)
    (hz : IsPrimitiveRoot z Q) (m : ℕ → ℕ) :
    ∃ U : ℤ[X], aeval z (cyclotomic t ℤ ^ m t) = (F167.factor m Q t:ℂ)*aeval z U := by
  by_cases hu : Q ∣ t ∧ IsPrimePow (t/Q)
  · obtain ⟨p,i,hp,he⟩ := power_cases hu.2
    have hh : t = Q*p^(i+1) := by rw [← he,Nat.mul_div_cancel' hu.1]
    have hv : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hφ : (Q.totient:ℝ) ≤ t.totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hu.1)
    obtain ⟨U,hU⟩ := higher_multiple hp hq hz (i+1)
    rw [← hh] at hU
    refine ⟨U^(m t),?_⟩
    rw [F167.factor,F167.primeRatio,if_pos hu,he,minFac_pow_succ hp,
      min_eq_left ((one_le_div hv).mpr hφ),mul_one,Nat.ceil_natCast,
      _root_.map_pow,hU,mul_pow,Nat.cast_pow,_root_.map_pow]
  exact ⟨cyclotomic t ℤ ^ m t,by rw [F167.factor_one m Q t hu (fun e => hd e.1),Nat.cast_one,one_mul]⟩

theorem outer_unit (hq : 0 < Q) (ht : 0 < t) (hd : ¬t ∣ Q) (m : ℕ → ℕ) :
    ∃ V, UnitAt Q V ∧ ∀ w : ℂ, IsPrimitiveRoot w Q →
      aeval w (cyclotomic t ℤ ^ m t * V) = (F167.factor m Q t:ℂ) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp Q hq.ne'
  obtain ⟨A,hA⟩ := scalar_iff.mp (factor_scalar hq ht (fun h => hd (dvd_of_eq h.symm)) m)
  obtain ⟨B,hB⟩ := outer_multiple hq ht hd hz m
  have ht' : AssociatedAt z (aeval z (cyclotomic t ℤ ^ m t)) (aeval z (F167.factor m Q t:ℤ[X])) := by
    refine ⟨A,B,?_,?_⟩
    · rw [cyclo_dvd_iff hq hz,_root_.map_sub,_root_.map_mul,sub_eq_zero] at hA
      exact hA.symm
    rw [map_natCast,hB]
  obtain ⟨V,hV,he⟩ := associate_unit hq hz ht'
    (by rw [map_natCast]; exact_mod_cast (F167.factor_pos m Q t).ne')
  exact ⟨V,hV,fun w hw => (he w hw).trans (map_natCast _ _)⟩

end
end XII
