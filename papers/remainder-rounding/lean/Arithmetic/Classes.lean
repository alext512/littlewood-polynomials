import Arithmetic.Necessity

/-! Interpretation and independence of integer representatives.
All powers of X are evaluated at nonzero roots. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {s : Finset ℕ} {l n : ℕ} {r : Bool} {P V G H : ℤ[X]} {c : ℝ} {w : ℕ → ℝ}

theorem list_dvd_iff (hs : ∀ i ∈ s, 0 < i) (F : ℤ[X]) :
    listPoly s ∣ F ↔ ∀ d ∈ s, ∀ z : ℂ, IsPrimitiveRoot z d → aeval z F = 0 := by
  constructor
  · intro h d hd z hz
    exact (cyclo_dvd_iff (hs d hd) hz _).mp ((dvd_prod_of_mem _ hd).trans h)
  · intro h
    have H := cyclo_prod_dvd s (fun _ => 1) (Q := F) (by
      intro d hd
      rw [pow_one]
      have hp := Complex.isPrimitiveRoot_exp d (hs d hd).ne'
      exact (cyclo_dvd_iff (hs d hd) hp _).mpr (h d hd _ hp))
    simpa only [pow_one,listPoly] using H

theorem eval_reverse {z : ℂ} (hz : z ≠ 0) (Q : ℤ[X]) :
    aeval z Q.reverse = z ^ Q.natDegree * aeval z⁻¹ Q := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z⁻¹ Q
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv] at he
  rw [aeval_def,aeval_def,mul_comm]
  exact (div_eq_iff (pow_ne_zero _ hz)).mp he

theorem classMirror_iff (hs : ∀ i ∈ s, 0 < i) :
    ClassMirror (listPoly s) G l ↔
      ∀ d ∈ s, ∀ z : ℂ, IsPrimitiveRoot z d → aeval z G = z^l * aeval z⁻¹ G := by
  rw [ClassMirror,list_dvd_iff hs]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  have hn := hz.ne_zero (hs d hd).ne'
  rw [_root_.map_sub,map_mul,map_mul,_root_.map_pow,_root_.map_pow,aeval_X,eval_reverse hn,
    sub_eq_zero,mul_left_comm (z^l),mul_right_inj' (pow_ne_zero _ hn)]

theorem classMirror_congr (hs : ∀ i ∈ s, 0 < i) (hGH : listPoly s ∣ G - H) :
    ClassMirror (listPoly s) G l ↔ ClassMirror (listPoly s) H l := by
  have e := (list_dvd_iff hs _).mp hGH
  simp only [map_sub,sub_eq_zero] at e
  rw [classMirror_iff hs,classMirror_iff hs]
  exact forall_congr' fun d => forall_congr' fun hd => forall_congr' fun z =>
    forall_congr' fun hz => by rw [e d hd z hz,e d hd _ hz.inv]

theorem Parity.replace (h : Parity n P V G) (hGH : V ∣ G - H) : Parity n P V H := by
  obtain ⟨Q,hq,hg⟩ := h
  have e := Polynomial.map_dvd modTwo hGH
  rw [Polynomial.map_sub] at e
  exact ⟨Q,hq,by simpa only [sub_sub_sub_cancel_left] using dvd_sub hg e⟩

theorem Realizes.replace (h : Realizes n P V G w) (hGH : V ∣ G - H) :
    Realizes n P V H w := by
  have e := Polynomial.map_dvd toReal (mul_dvd_mul_left P hGH)
  rw [mul_sub,Polynomial.map_sub] at e
  exact (show (P*V).map toReal ∣ _ from
    by simpa only [sub_add_sub_cancel] using dvd_add h e)

theorem Feasible.replace (hs : ∀ i ∈ s, 0 < i) (h : Feasible n r P (listPoly s) G c)
    (hGH : listPoly s ∣ G - H) : Feasible n r P (listPoly s) H c := by
  obtain ⟨⟨hp,hr⟩,w,hw,hg⟩ := h
  exact ⟨⟨hp.replace hGH,fun he => (classMirror_congr hs hGH).mp (hr he)⟩,
    w,hw,hg.replace hGH⟩

theorem Feasible.representative_iff (hs : ∀ i ∈ s, 0 < i) (hGH : listPoly s ∣ G - H) :
    Feasible n r P (listPoly s) G c ↔ Feasible n r P (listPoly s) H c :=
  ⟨fun h => h.replace hs hGH,fun h => h.replace hs (by simpa using dvd_neg.mpr hGH)⟩

theorem Realizes.remainder_iff (hp : P.Monic) (hv : V.Monic) :
    Realizes n P V G w ↔
      wordPoly ℝ n w %ₘ (P*V).map toReal = (P*G).map toReal %ₘ (P*V).map toReal := by
  rw [Realizes,← modByMonic_eq_zero_iff_dvd ((hp.mul hv).map toReal),
    sub_modByMonic,sub_eq_zero]

end
end Arithmetic
