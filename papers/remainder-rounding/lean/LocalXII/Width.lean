import LocalXII.Grade
import LocalXII.LogWidth
import LocalXII.Span

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d q w : ℕ} {δ : ℝ}

/-- The stronger single test used by the doubling search in §3. -/
structure WidthTest (d q w : ℕ) (δ : ℝ) : Prop where
  size : N d + 1 ≤ w
  low : 10*d^2 ≤ w
  check : 1000*(d:ℝ)^3*(J d q (2*w)+10) ≤ w*δ

theorem WidthTest.good (t : WidthTest d q w δ) (p : Params d q δ) : Sizes d q w δ := by
  refine ⟨p,t.low,fun m lo hi => ⟨t.size.trans lo,?_,t.low.trans lo⟩⟩
  have up : J d q m ≤ J d q (2*w) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.log_mono_right hi) _)
  have pd := p.pos
  exact le_trans (by gcongr) (t.check.trans (by gcongr))

theorem test_at (p : Params d q δ) (u : supportBase d ^ 40 ≤ w)
    (log : 1 + (Nat.log 2 (2*w):ℝ) ≤ 32*((supportBase d:ℝ)^40)*logSlack δ)
    (low : (supportBase d:ℝ)^80*logSlack δ ≤ w*δ) : WidthTest d q w δ := by
  obtain ⟨a,b⟩ := base_room p.dpos
  refine ⟨a.trans u,b.trans u,?_⟩
  have f : 32 * (1000*(d:ℝ)^3*((J0 d q:ℝ)+10)) ≤ (supportBase d:ℝ)^40 := by
    exact_mod_cast cubic_payment p.dpos p.upper
  have high : (J d q (2*w):ℝ)+10 ≤
      ((J0 d q:ℝ)+10) * (1+(Nat.log 2 (2*w):ℝ)) := by
    rw [J]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*w))]
  have hl := log_lower p.pos p.cap
  have h0 : 0 ≤ logSlack δ := by linarith
  calc
    _ ≤ 1000*(d:ℝ)^3*(((J0 d q:ℝ)+10) * (32*(supportBase d:ℝ)^40*logSlack δ)) :=
      mul_le_mul_of_nonneg_left (high.trans (mul_le_mul_of_nonneg_left log (by positivity)))
        (by positivity)
    _ = (32*(1000*(d:ℝ)^3*((J0 d q:ℝ)+10))) * ((supportBase d:ℝ)^40*logSlack δ) := by
      ring
    _ ≤ (supportBase d:ℝ)^40*((supportBase d:ℝ)^40*logSlack δ) :=
      mul_le_mul_of_nonneg_right f (by positivity)
    _ = (supportBase d:ℝ)^80*logSlack δ := by ring
    _ ≤ _ := low

theorem width_witness (p : Params d q δ) :
    ∃ j : ℕ, WidthTest d q (2^j) δ ∧
      ((2^j:ℕ):ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ := by
  let x := (supportBase d:ℝ)^40
  have xp : 2 ≤ x := by
    have le := (base_bounds d p.dpos).1
    unfold x
    exact_mod_cast (show 2 ≤ supportBase d ^ 40 from
      (show 2 ≤ supportBase d by omega).trans (Nat.le_self_pow (by decide : 40 ≠ 0) _))
  have u := p.pos
  have e := p.cap
  have l := log_lower u e
  have xl : 1 ≤ x*logSlack δ := by nlinarith
  have ge : x ≤ x^2*logSlack δ/δ := by
    rw [le_div_iff₀ u,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.trans xl) (by linarith)
  obtain ⟨j,lo,hi⟩ := dyadic_choice ((by linarith : 1 < x).trans_le ge)
  have hw : supportBase d ^ 40 ≤ 2^j := by
    have h := ge.trans lo
    unfold x at h
    exact_mod_cast h
  have large := (div_le_iff₀ u).mp lo
  have ub : ((2^j:ℕ):ℝ) ≤ 4*x^2*logSlack δ/δ := hi.trans_eq (by ring)
  have endpt := endpoint_log u e xp (by positivity) ub
  have eq : x^2 = (supportBase d:ℝ)^80 := by unfold x; ring
  rw [eq] at large ub
  exact ⟨j,test_at p hw endpt large,ub⟩

/-- Least successful doubling, so no logarithms of real data need be tested. -/
theorem first_width (p : Params d q δ) :
    ∃ j : ℕ, WidthTest d q (2^j) δ ∧ (∀ i < j, ¬WidthTest d q (2^i) δ) ∧
      Sizes d q (2^j) δ ∧ ((2^j:ℕ):ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ := by
  classical
  obtain ⟨j,t,cap⟩ := width_witness p
  have ex : ∃ k : ℕ, WidthTest d q (2^k) δ := ⟨j,t⟩
  have h := Nat.find_spec ex
  exact ⟨_,h,fun _ e => Nat.find_min ex e,h.good p,le_trans
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.find_min' ex t)) cap⟩

end
end LocalXII
