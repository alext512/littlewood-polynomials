import Arithmetic.Period
import Arithmetic.Contract

/-! Arithmetic and analytic transport on each length progression. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m k n b l : ℕ} {u : ℕ → ℝ} {s : Finset ℕ} {G P V : ℤ[X]} {r : Bool}

theorem ones_shift (n b : ℕ) :
    ones F₂ (n+2*b) = X^b * ones F₂ n + (1+X^(n+b)) * ones F₂ b := by
  apply mul_right_cancel₀ (show (X-1:F₂[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:F₂))
  rw [ones,ones,ones,add_mul,mul_assoc,mul_assoc,geom_sum_mul,geom_sum_mul,geom_sum_mul,
    two_mul,pow_add,pow_add,pow_add]
  ring

theorem Parity.shift (h : Parity n P V G) (hv : (P*V).map modTwo ∣ ones F₂ b) :
    Parity (n+2*b) P V (X^b*G) := by
  obtain ⟨Q,hq,hg⟩ := h
  obtain ⟨A,hA⟩ := hv
  rw [Polynomial.map_mul] at hA
  refine ⟨X^b*Q+(1+X^(n+b))*V.map modTwo*A,?_,?_⟩
  · rw [ones_shift,hq,hA]
    ring
  · rw [Polynomial.map_mul,Polynomial.map_pow,map_X,← sub_sub,← mul_sub]
    exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem ClassMirror.shift (h : ClassMirror (listPoly s) G l) (hs : ∀ i ∈ s, 0 < i)
    (b : ℕ) : ClassMirror (listPoly s) (X^b*G) (l+2*b) := by
  rw [classMirror_iff hs] at h ⊢
  intro d hd z hz
  have hn := pow_ne_zero b (hz.ne_zero (hs d hd).ne')
  rw [map_mul,map_mul,_root_.map_pow,_root_.map_pow,aeval_X,aeval_X,h d hd z hz,
    two_mul,pow_add,pow_add,inv_pow]
  field_simp
  ring

theorem Roster.admissible_shift (hs : Roster m k s) (hn : InBlock m n)
    (h : Admissible n r (orderPoly m k) (listPoly s) G) (hb : period m k s ∣ b) :
    Admissible (n+2*b) r (orderPoly m k) (listPoly s) (X^b*G) := by
  refine ⟨h.1.shift (hs.binary_period hb),?_⟩
  intro hr
  have ha := hs.room.grade hn hs.bound hs.sub
  have := hn.pos
  rw [show n+2*b-1-(orderPoly m k).natDegree =
    n-1-(orderPoly m k).natDegree+2*b by omega]
  exact (h.2 hr).shift (fun _ hd => (hs.primePow hd).pos) _

theorem Roster.interval (hs : Roster m k s) (hn : InBlock m n)
    (hN : InBlock m (n+2*b)) (hb : period m k s ∣ b) (hb' : m^100 ≤ b)
    (h : Feasible n r (orderPoly m k) (listPoly s) G 1) :
    Feasible (n+2*b) r (orderPoly m k) (listPoly s) (X^b*G) (1-loss m (n+2*b) b) := by
  obtain ⟨ha,u,hu,hw⟩ := h
  exact ⟨hs.admissible_shift hn ha hb,hs.contract hN hb' hu hw⟩

theorem word_pad (n b : ℕ) (u : ℕ → ℝ) :
    wordPoly ℝ (n+2*b) (Margin.pad n b u) = X^b * wordPoly ℝ n u := by
  change wordPoly ℝ (Margin.width n b) _ = _
  rw [wordPoly,Margin.restrict_sum (n := n) (b := b) (by
    intro i hi; rw [Margin.outside hi,map_zero,zero_mul]),Margin.reindex,wordPoly,mul_sum]
  exact sum_congr rfl fun j hj => by rw [Margin.inside_shift _ (mem_range.mp hj),pow_add]; ring

theorem Realizes.center (h : Realizes n P V G u) (b : ℕ) :
    Realizes (n+2*b) P V (X^b*G) (Margin.pad n b u) := by
  rw [Realizes,word_pad,mul_left_comm P,Polynomial.map_mul (p := X^b),Polynomial.map_pow,map_X,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Roster.center (hs : Roster m k s) (hn : InBlock m n) (hb : period m k s ∣ b)
    (h : Feasible n r (orderPoly m k) (listPoly s) G 1) :
    Feasible (n+2*b) r (orderPoly m k) (listPoly s) (X^b*G) 1 := by
  obtain ⟨ha,u,hu,hw⟩ := h
  refine ⟨hs.admissible_shift hn ha hb,_,?_,hw.center b⟩
  intro j _
  by_cases hh : j ∈ Margin.inside n b
  · obtain ⟨hl,hh⟩ := mem_Ico.mp hh
    have he := Margin.inside_shift (u := u) b (show j-b < n by omega)
    rw [Nat.add_sub_of_le hl] at he
    rw [he]
    exact hu _ (by omega)
  · rw [Margin.outside hh,abs_zero]
    exact zero_le_one

end
end Arithmetic
