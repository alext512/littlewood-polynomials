import Arithmetic.Coordinates

/-! The missed degree-zero targets are charged against a single
dual coefficient, even if the discarded product exceeds the word length. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

def Unpaid (n : ℕ) (t : Finset ℕ) (z : ℂ) : Prop := z ∉ nodes t ∧ ¬orderOf z ∣ n
def Affordable (k n : ℕ) (s t : Finset ℕ) (E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ p ∈ s, p ∉ t → ¬p ∣ n → Real.exp (score k p) ≤ E

structure Charge (m n : ℕ) (s t : Finset ℕ) (Q : Amplitudes) (L : ℕ) (Z : ℝ) : Prop where
  nonneg : 0 ≤ Z
  covers : ∀ z ∈ nodes s, Unpaid n t z → ‖eval 0 (Q z)‖ ≤ Z
  dominated : ∀ (x : ℝ) (j : ℕ), max ‖signal t Q x j‖ Z ≤ envelope m L (signal s Q x) j

variable {m k n L : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {E Z : ℝ} {z : ℂ}
  {w u : ℕ → ℝ} {G : ℤ[X]} {r : Bool}

theorem Scaled.constant (hq : Scaled m k s Q) (hc : Cut s t L) (hs : Roster m k s)
    (hd : (orderPoly m k).map modTwo ∣ ones F₂ n)
    (hz : z ∈ nodes s) (hu : Unpaid n t z) : (Q z).natDegree ≤ 0 := by
  have hp := (hc.removed hz hu.1).1
  have hh := hq.degree z hz
  rwa [nodeCap,if_neg (node_removed hz hu.1).2.2,hp.missing hs hu.2 hd] at hh

theorem Scaled.charge (hq : Scaled m k s Q) (hc : Cut s t L) (hs : Roster m k s)
    (hd : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    ∃ Z, Charge m n s t Q L Z := by
  let f := fun z => if Unpaid n t z then ‖eval 0 (Q z)‖ else 0
  obtain ⟨z,hz,hmax⟩ := exists_max_image (nodes s) f ⟨1,one_node s⟩
  refine ⟨f z,?_,?_,?_⟩
  · unfold f
    split <;> positivity
  · intro w hw hu
    exact (show ‖eval 0 (Q w)‖ = f w by simp [f,hu]).trans_le (hmax w hw)
  · intro x j
    have hh := hc.signal_le hs Q x j
    apply max_le hh
    unfold f
    split_ifs with hu
    · have he := hc.isolated_le hs hz hu.1 Q x j
      have ha := eq_C_of_natDegree_le_zero (hq.constant hc hs hd hz hu)
      rwa [ha,eval_C] at he ⊢
    · exact (norm_nonneg _).trans hh

theorem Charge.term (hZ : Charge m n s t Q L Z) (hq : Scaled m k s Q)
    (hc : Cut s t L) (hs : Roster m k s) (he : Affordable k n s t E)
    (hd : (orderPoly m k).map modTwo ∣ ones F₂ n)
    (hw : Realizes n (orderPoly m k) (listPoly s) G w)
    (hr : ∀ p ∈ s, p ∉ t → Restored m k n p G)
    (hz : z ∈ nodes s) (hn : z ∉ nodes t) :
    (pairing n w Q z).re ≤ Z * ((m:ℝ)^11 * E) := by
  obtain ⟨h0,h1,h2⟩ := node_removed hz hn
  have hp := (hc.removed hz hn).1
  have hg := hr _ h0 h1
  have hM := hs.moment (Subset.refl _) hw hz
  by_cases hu : orderOf z ∣ n
  · have hl := hq.degree z hz
    rw [nodeCap,if_neg h2] at hl hM
    have hh := pairing_zero (u := w) (n := n) hl fun r h =>
      (hM r h).trans (hg.vanish hp hs hu (node_root hz).2.2 r h)
    rw [hh,Complex.zero_re]
    exact mul_nonneg hZ.nonneg (mul_nonneg (by positivity) he.1)
  · have hf : Unpaid n t z := ⟨hn,hu⟩
    rw [pairing_constant (hq.constant hc hs hd hz hf),hM 0 (Nat.zero_le _)]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul (hZ.covers z hz hf)
      ((hg.price hp hs hu (node_root hz).2.2).trans
        (mul_le_mul_of_nonneg_left (he.2 _ h0 h1 hu) (by positivity))) (norm_nonneg _) hZ.nonneg

theorem Charge.bill (hZ : Charge m n s t Q L Z) (hq : Scaled m k s Q)
    (hc : Cut s t L) (hs : Roster m k s) (he : Affordable k n s t E)
    (hd : (orderPoly m k).map modTwo ∣ ones F₂ n)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u)
    (hw : Realizes n (orderPoly m k) (listPoly s) G w)
    (hr : ∀ p ∈ s, p ∉ t → Restored m k n p G) :
    functional s Q n w ≤ functional t Q n u + (m:ℝ)^25 * E * Z := by
  rw [hq.equal hs hc.sub hu hw,functional_expand,functional_expand,
    ← sum_sdiff (nodes_mono hc.sub),add_comm]
  apply add_le_add le_rfl
  have hh := sum_le_card_nsmul (nodes s \ nodes t) (fun z => (pairing n w Q z).re)
    (Z * ((m:ℝ)^11 * E)) (fun z hz =>
      hZ.term hq hc hs he hd hw hr (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
  rw [nsmul_eq_mul] at hh
  have hN : ((nodes s \ nodes t).card:ℝ) ≤ (m:ℝ)^14 := by
    exact_mod_cast (card_le_card sdiff_subset).trans hs.node_count
  exact hh.trans ((mul_le_mul_of_nonneg_right hN (mul_nonneg hZ.nonneg
    (mul_nonneg (by positivity) he.1))).trans_eq (by ring))

theorem Cut.obstruction (hc : Cut s t L) (hs : Roster m k s)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (he : Affordable k n s t E)
    {c : ℝ} (hc0 : 0 ≤ c)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u)
    (hf : ¬∃ H, Feasible n r (orderPoly m k) (listPoly s) H c) :
    ∃ Q Z, SupportRow m k n s Q ∧ Charge m n s t Q L Z ∧
      c * n < functional t Q n u + (m:ℝ)^25 * E * Z := by
  obtain ⟨H,hH,hGH,hr⟩ := hs.glue hn hc.sub (fun p hp h => (hc.remove p hp h).1) ha
  obtain ⟨Q,w,hq,hw,hb⟩ := hs.dual hn hn' hH hc0 (fun h => hf ⟨H,h⟩)
  obtain ⟨Z,hZ⟩ := hq.toScaled.charge hc hs ha.1.dvd
  exact ⟨Q,Z,hq,hZ,hb.trans_le (hZ.bill hq.toScaled hc hs he ha.1.dvd (hu.replace hGH) hw hr)⟩

end
end Arithmetic
