import Arithmetic.NearestDFT
import Arithmetic.ShortClosure

/-! The exact scalar in §19, including when p−1 divides k. -/
namespace Arithmetic
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

def missingScalar (k p : ℕ) := p^⌈(k:ℝ)/(p-1:ℕ)⌉₊

variable {m k n p : ℕ} {s : Finset ℕ} {G B : ℤ[X]} {r : Bool}

theorem missingScalar_pos (hp : p.Prime) (k : ℕ) : 0 < missingScalar k p :=
  pow_pos hp.pos _

theorem Lone.ceiling (hp : Lone p s) (hs : Roster m k s) (h : mult m k p = 0) :
    ScalarIn (cyclotomic p ℤ) (orderPoly m k) (missingScalar k p) := by
  let a := ⌈(k:ℝ)/(p-1:ℕ)⌉₊
  have he : k ≤ p.totient*a := by
    have hh : (0:ℝ) < ↑(p-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.prime.one_lt
    have hd : (k:ℝ) ≤ a * (↑(p-1:ℕ):ℝ) := (div_le_iff₀ hh).mp (Nat.le_ceil _)
    rw [Nat.totient_prime hp.prime,mul_comm]
    exact_mod_cast hd
  have hy := (scalar_first hp.prime.isPrimePow).pow a
  rw [← pow_mul,hp.prime.minFac_eq] at hy
  have ht := (hy.of_right (pow_dvd_pow _ he)).mul (scalar_one_iff.mpr (hp.co_matrix hs))
  rw [mul_one] at ht
  rw [hs.order,← mul_prod_erase _ _ hp.mem,h,pow_zero,one_mul]
  exact ht

theorem missingScalar_le (hp : p.Prime) (k : ℕ) :
    (missingScalar k p:ℝ) ≤ p * Real.exp (score k p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hh : (0:ℝ) < ↑(p-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  rw [← Real.log_le_log_iff (by exact_mod_cast missingScalar_pos hp k) (by positivity),
    Real.log_mul hp0.ne' (Real.exp_pos _).ne',Real.log_exp,score,hp.minFac_eq,Nat.totient_prime hp,
    missingScalar,Nat.cast_pow,Real.log_pow]
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k:ℝ)/(p-1:ℕ))
  have hl := mul_le_mul_of_nonneg_right hc.le (Real.log_natCast_nonneg p)
  rw [add_mul,one_mul,div_mul_eq_mul_div] at hl
  linarith

theorem Lone.half_target (hp : Lone p s) (hs : Roster m k s) (h : mult m k p = 0)
    (B : ℤ[X]) :
    ∃ R : ℤ[X], R.natDegree < p.totient ∧ ∀ z : ℂ, IsPrimitiveRoot z p →
      ‖aeval z (4*orderPoly m k*R + B)‖ ≤ 2*(missingScalar k p:ℝ)*p := by
  let A := C (-(1:ℝ)/2) * B.map toReal
  obtain ⟨R,hR,he⟩ := preimage_round hp.prime.pos (hp.ceiling hs h)
    (missingScalar_pos hp.prime k) A
  refine ⟨R,hR,fun z hz => ?_⟩
  have hh : aeval z (4*orderPoly m k*R+B) =
      2 * (aeval z (2*orderPoly m k*R) - eval z (A.map rC)) := by
    rw [show A = _ from rfl,Polynomial.map_mul,map_C,rC_toReal,eval_mul,eval_C,eval_toC]
    simp only [map_add,map_mul,map_ofNat,rC,Complex.ofRealHom_eq_coe,
      Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [hh,norm_mul,Complex.norm_ofNat,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (he z hz) (by norm_num)

theorem Lone.fifty (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n)
    (hmiss : ¬p ∣ n) (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    ∃ G, Admissible n r (orderPoly m k) (listPoly s) G ∧
      ∀ z : ℂ, IsPrimitiveRoot z p → ‖aeval z (orderPoly m k * G)‖ ≤
        2*(missingScalar k p:ℝ)*p := by
  obtain ⟨B,hB⟩ := hs.free_base hn hq
  obtain ⟨R,hR,he⟩ := hp.half_target hs (hp.missing hs hmiss hq) B
  let H := 4*orderPoly m k*R + B
  have hh : H.natDegree ≤ n-1 := by
    have hg := hs.room.grade hn hs.bound hs.sub
    have hl := natDegree_le_of_dvd (show cyclotomic p ℤ ∣ listPoly s from
      dvd_prod_of_mem _ hp.mem) (list_monic _).ne_zero
    rw [natDegree_cyclotomic] at hl
    apply natDegree_add_le _ _ |>.trans
    apply max_le _ hB.1
    refine natDegree_mul_le.trans ?_
    have ht : (4*orderPoly m k).natDegree ≤ (orderPoly m k).natDegree := by
      simpa only [natDegree_ofNat,zero_add] using
        (natDegree_mul_le (p := (4:ℤ[X])) (q := orderPoly m k))
    omega
  have hd : 4*orderPoly m k ∣ H-B := by rw [show H = _ from rfl,add_sub_cancel_right]; exact dvd_mul_right _ _
  obtain ⟨D,hD,ha⟩ := average_four hs.rev hB.1 hh (hB.2.2.2 rfl) hd
  have hu : orderPoly m k ∣ D := by
    simpa using dvd_add ((dvd_mul_left _ _).trans ha) hB.dvd
  have hq' := (even_correction ha).trans hB.2.1
  obtain ⟨G,hG,hg⟩ := hs.from_fixed (r := r) hn hu (average_le hh hD) hq' (average_fixed hD)
  refine ⟨G,hg,?_⟩
  rw [← hG]
  exact eval_average_le hh hD he hp.prime.pos

end
end Arithmetic
