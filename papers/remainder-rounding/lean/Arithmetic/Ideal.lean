import Arithmetic.Norm
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Two-generator calculations over the integers. An explicit integer in
the ideal suffices for rounding and also bounds a conjugate product. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def ScalarIn (P Q : ℤ[X]) (c : ℕ) : Prop :=
  ∃ A B : ℤ[X], A*P + B*Q = (c:ℤ[X])

variable {P Q W : ℤ[X]} {a b d e g : ℕ}

theorem ScalarIn.swap (h : ScalarIn P Q a) : ScalarIn Q P a := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨B,A,(add_comm _ _).trans h⟩

theorem scalar_iff : ScalarIn P Q a ↔ ∃ U : ℤ[X], P ∣ (a:ℤ[X]) - Q*U := by
  constructor
  · rintro ⟨A,B,h⟩
    exact ⟨B,A,by rw [← h,mul_comm Q,add_sub_cancel_right,mul_comm]⟩
  · rintro ⟨B,A,h⟩
    exact ⟨A,B,by rw [mul_comm A,mul_comm B,← h,sub_add_cancel]⟩

theorem ScalarIn.of_right (h : ScalarIn P Q a) (hd : W ∣ Q) : ScalarIn P W a := by
  obtain ⟨U,hU⟩ := scalar_iff.mp h
  obtain ⟨D,rfl⟩ := hd
  exact scalar_iff.mpr ⟨D*U,by rwa [← mul_assoc]⟩

theorem ScalarIn.mul (h : ScalarIn P Q a) (g : ScalarIn P W b) :
    ScalarIn P (Q*W) (a*b) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨D,E,g⟩ := g
  refine ⟨A*(b:ℤ[X])+B*Q*D,B*E,?_⟩
  rw [Nat.cast_mul]
  linear_combination (b:ℤ[X]) * h + (B*Q) * g

theorem ScalarIn.one (P : ℤ[X]) : ScalarIn P 1 1 := ⟨0,1,by simp⟩

theorem ScalarIn.pow (h : ScalarIn P Q a) (i : ℕ) : ScalarIn P (Q^i) (a^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; exact .one _
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem ScalarIn.prod {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (v : ι → ℕ)
    (h : ∀ i ∈ s, ScalarIn P (f i) (v i)) :
    ScalarIn P (∏ i ∈ s, f i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact .one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scalar_one_iff : ScalarIn P Q 1 ↔ IsCoprime P Q := by
  simp only [ScalarIn,Nat.cast_one,IsCoprime]

theorem ScalarIn.isCoprime (ha : ScalarIn P Q a) (hb : ScalarIn P Q b)
    (h : Nat.Coprime a b) : IsCoprime P Q := by
  obtain ⟨A,B,ha⟩ := ha
  obtain ⟨D,E,hb⟩ := hb
  have hc : IsCoprime (a:ℤ[X]) b := by
    have := (Nat.isCoprime_iff_coprime.mpr h).map (Int.castRingHom ℤ[X])
    simpa using this
  obtain ⟨U,V,hc⟩ := hc
  exact ⟨U*A + V*D,U*B + V*E,by linear_combination U * ha + V * hb + hc⟩

theorem diff_gcd (d e : ℕ) :
    ∃ A B : ℤ[X], A * (X^d-1) + B * (X^e-1) = X^(Nat.gcd d e)-1 := by
  induction d,e using Nat.gcd.induction with
  | H0 e => exact ⟨0,1,by simp⟩
  | H1 d e _ ih =>
    obtain ⟨A,B,h⟩ := ih
    rw [Nat.gcd_rec]
    obtain ⟨D,hD⟩ : (X^d - 1 : ℤ[X]) ∣ (X^e-1) - (X^(e%d)-1) := by
      have hh := sub_one_dvd_pow_sub_one (X^d : ℤ[X]) (e/d)
      convert dvd_mul_of_dvd_right hh (X^(e%d)) using 1
      rw [mul_sub,mul_one,← pow_mul,← pow_add,Nat.mod_add_div]
      ring
    exact ⟨B - A*D,A,by linear_combination h + A*hD⟩

def geom (d c : ℕ) : ℤ[X] := ∑ i ∈ range c, (X^d)^i

theorem geom_factor (d c : ℕ) : geom d c * (X^d-1) = X^(d*c)-1 := by
  rw [geom,geom_sum_mul,← pow_mul]

theorem geom_at (d c : ℕ) : (X^d-1) ∣ geom d c - (c : ℤ[X]) := by
  have he : (∑ _i ∈ range c, (1:ℤ[X])) = (c:ℤ[X]) := by simp
  rw [geom,← he,← sum_sub_distrib]
  exact dvd_sum fun i _ => sub_one_dvd_pow_sub_one (X^d) i

theorem cyclo_dvd_geom (hd : 0 < d) (hg : g ∣ d) (hn : ¬d ∣ g) :
    cyclotomic d ℤ ∣ geom g (d/g) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have he := geom_factor g (d/g)
  rw [Nat.mul_div_cancel' hg] at he
  have hu := (cyclotomic.dvd_X_pow_sub_one d ℤ)
  rw [← he,cyclo_dvd_iff hd hz,map_mul,mul_eq_zero] at hu
  refine (cyclo_dvd_iff hd hz _).mpr (hu.resolve_right ?_)
  rw [_root_.map_sub,_root_.map_pow,aeval_X,map_one,sub_eq_zero,hz.pow_eq_one_iff_dvd]
  exact hn

theorem coprime_incomparable (hd : 0 < d) (he : 0 < e) (hde : ¬d ∣ e) (hed : ¬e ∣ d) :
    IsCoprime (cyclotomic d ℤ) (cyclotomic e ℤ) := by
  let g := Nat.gcd d e
  have hgd := Nat.gcd_dvd_left d e
  have hge := Nat.gcd_dvd_right d e
  have hdg : ¬ d ∣ g := fun h => hde (h.trans hge)
  have heg : ¬ e ∣ g := fun h => hed (h.trans hgd)
  have hg : IsCoprime (geom g (d/g)) (geom g (e/g)) := by
    obtain ⟨A,B,h⟩ := diff_gcd d e
    refine ⟨A,B,?_⟩
    have h0 : (X^g-1 : ℤ[X]) ≠ 0 := by
      simpa using X_pow_sub_C_ne_zero (show 0 < g from Nat.gcd_pos_of_pos_left e hd) (1:ℤ)
    apply mul_right_cancel₀ h0
    rw [add_mul,mul_assoc,mul_assoc B,geom_factor,geom_factor,
      Nat.mul_div_cancel' hgd,Nat.mul_div_cancel' hge,one_mul]
    exact h
  exact (hg.of_isCoprime_of_dvd_left (cyclo_dvd_geom hd hgd hdg)).of_isCoprime_of_dvd_right
    (cyclo_dvd_geom he hge heg)

end
end Arithmetic
