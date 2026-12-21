import Arithmetic.Multiplicity
import Arithmetic.Reversal

/-! No asymptotic assumption is needed for an order inside the cap. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {r : Bool} {P V G : ℤ[X]} {u : Obstruction.Word}

theorem feasible_quotient (hn : 0 < n) (hu : Obstruction.Signs n u) (hr : Meets r n k u)
    (hp : P.reverse = C ((-1:ℤ)^k) * P) (hG : Obstruction.polynomial n u = P * G)
    (V : ℤ[X]) : Feasible n r P V G 1 := by
  refine ⟨⟨⟨G.map modTwo,?_,by rw [sub_self]; exact dvd_zero _⟩,
    fun h => quotient_mirror hn hu (hr h) hp hG V⟩,fun i => (u i : ℝ),?_,?_⟩
  · rw [← signs_parity hu,hG,Polynomial.map_mul]
  · intro j hj
    rcases hu j hj with h|h <;> simp [h]
  · change (P * V).map toReal ∣ wordPoly ℝ n (fun i => toReal (u i)) - _
    rw [← word_map,← hG,show wordPoly ℤ n u = Obstruction.polynomial n u from rfl,sub_self]
    exact dvd_zero _

/-- Every length in a positive dyadic block and every real threshold are covered
for requests inside the cap, with no separate size restriction on k. -/
theorem finite_necessity (hm : 0 < m) (hn : InBlock m n) (hk : 0 < k)
    (hcap : k ≤ cap m) (h : AtLeast n k r) (a : ℝ) : Box m n k r a 1 := by
  have hb : k ≤ 2 * block m := (h.lt_length hn.pos).le.trans hn.2.le
  obtain ⟨f,ho,hf⟩ := h
  obtain ⟨G,hG⟩ := orderPoly_dvd hm hn.2.le hb (signs_signs f) ho
  exact ⟨G,hk,hcap,feasible_quotient hn.pos (signs_signs f) hf (reverse_order hm hb) hG _⟩

theorem Parity.dvd (h : Parity n P V G) : P.map modTwo ∣ ones (ZMod 2) n :=
  ⟨h.choose,h.choose_spec.1⟩

theorem Parity.degree (hn : 0 < n) (h : Parity n P V G) (hp : P.Monic) :
    P.natDegree < n := by
  obtain ⟨nz,hg⟩ := ones_exact (ZMod 2) hn
  have hd := natDegree_le_of_dvd h.dvd nz
  rw [hp.natDegree_map,hg] at hd
  omega

theorem Parity.quotient_iff (hp : P.Monic) : Parity n P V G ↔
    P.map modTwo ∣ ones (ZMod 2) n ∧
    V.map modTwo ∣ G.map modTwo - (ones (ZMod 2) n /ₘ P.map modTwo) := by
  constructor
  · rintro ⟨Q,hq,hv⟩
    refine ⟨⟨Q,hq⟩,?_⟩
    rwa [hq,mul_divByMonic_cancel_left _ (hp.map modTwo)]
  · rintro ⟨⟨Q,hq⟩,hv⟩
    exact ⟨Q,hq,by rwa [hq,mul_divByMonic_cancel_left _ (hp.map modTwo)] at hv⟩

theorem Success.strict_order (hn : 0 < n) (h : Success m n k r a c G) : k < n := by
  have hdiv := h.2.2.1.1.dvd
  have hdiv' : (X-1 : (ZMod 2)[X])^k ∣ ones (ZMod 2) n := by
    refine dvd_trans ?_ hdiv
    rw [orderPoly,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
    exact dvd_mul_right _ _
  obtain ⟨nz,hg⟩ := ones_exact (ZMod 2) hn
  have hd := natDegree_le_of_dvd hdiv' nz
  have hx : (X-1 : (ZMod 2)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ZMod 2)
  rw [natDegree_pow,hx,hg] at hd
  omega

theorem Success.even (h : Success m n k r a c G) : Even n := by
  have hv := h.2.2.1.1.dvd
  obtain ⟨Q,hQ⟩ := hv
  have hzero := congrArg (eval (1 : ZMod 2)) hQ
  simp [ones,eval_finset_sum,orderPoly,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sub, h.1.ne'] at hzero
  exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd n 2).mp hzero)

theorem Box.even (h : Box m n k r a c) : Even n := h.choose_spec.even

theorem Feasible.mono {c' : ℝ} (h : Feasible n r P V G c) (hle : c ≤ c') :
    Feasible n r P V G c' := by
  obtain ⟨ha,w,hb,hw⟩ := h
  exact ⟨ha,w,fun i hi => (hb i hi).trans hle,hw⟩

theorem Box.mono {c' : ℝ} (h : Box m n k r a c) (hle : c ≤ c') : Box m n k r a c' := by
  obtain ⟨G,hk,hc,hf⟩ := h
  exact ⟨G,hk,hc,hf.mono hle⟩

theorem margin_pos (m : ℕ) (a : ℝ) : 0 < margin m a := by
  unfold margin
  positivity

theorem inner_outer (h : Inner m n k r) : Outer m n k r :=
  Box.mono h (sub_le_self _ (margin_pos _ _).le)

end
end Arithmetic
