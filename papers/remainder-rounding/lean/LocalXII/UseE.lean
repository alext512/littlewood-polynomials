import LocalXII.Usage
import LocalXII.Program

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Backend
open Spec SignReserve Schedule
variable {k D n q d w : ℕ} {mode : Option ℤ} {L G : ℤ[X]} {A : ℝ} {x y : Data}

theorem use_second (hk : 0 < k) (le : D₀ k ≤ D)
    (p : FirstStep n k mode A (leftZ n k mode x) (leftR n k mode x))
    (low : Reduced n (D₀ k) x) (long : 100*(D₀ k)^7 ≤ n)
    (rel : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (_ord : (X-1:ℤ[X])^(k+1) ∣ L)
    (large : 6*D^12 ≤ n) (price : P₀ D * ((D:ℝ)^7 + logSlack (1/2)) ≤ n*(1/2:ℝ))
    (sizes : Sizes d q w (1/2)) (bnd : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack (1/2)/(1/2))
    (issued : NextPlan G n k D mode x y) :
    Usage L G d w n D mode y (feedback G n k mode x) := by
  have hd := (D₀_two hk).trans le
  have prices := second_offer hk le large (LocalXII.spectrum G)
  have sl := p.slack hk le
  obtain ⟨len,margin,room⟩ := poly_guards hd dd sl.pos sl.upper prices.one bnd price
  have second : Plan (heavy (K k)) n D mode G
      (pack n (leftZ n k mode x).coeff %ₘ layers D (heavy (K k))) (feedback G n k mode x n) y := by
    rw [pack_back p.frame.fitZ]
    exact issued
  exact used rel c dd len margin sizes room prices sl
    (fun _ hi => feedback_eq rel c low long hi) second

theorem all_sites (hk : 0 < k) (cond : k < T n)
    (_ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) (second : (2*L.natDegree)^100 ≤ n) :
    ∀ J G q w x y, Setup n k mode L J G q w x y →
      Usage J G J.natDegree w n (max (D₀ k) L.natDegree) mode y (feedback G n k mode x) := by
  obtain ⟨cap,depth⟩ := large_first hk first
  let D := max (D₀ k) L.natDegree
  have two := D₀_two hk
  have a : D₀ k ≤ D := le_max_left _ _
  have j : L.natDegree ≤ D := le_max_right _ _
  have high : (2*D)^100 ≤ n := by
    unfold D
    rcases max_choice (D₀ k) L.natDegree with h|h
    · simpa only [h]
    · simpa only [h]
  obtain ⟨len,price⟩ := large_second (two.trans a) high
  have pos : 0 < D₀ k := (by decide : 0 < 2).trans_le two
  have hn : 0 < n := (pow_pos (Nat.mul_pos (by decide) pos) _).trans_le depth
  have long : 100*(D₀ k)^7 ≤ n := by
    rw [mul_pow] at depth
    exact (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
      (Nat.pow_le_pow_right pos (by decide : 7 ≤ 100))).trans depth
  have z : 0 < Z n k := Real.exp_pos _
  have ft : 6*(D₀ k:ℝ)^42*Z n k ≤ n := le_trans (by gcongr; norm_num) cap
  have prices := first_offer hk ft
  have gap₀ : 48*(D₀ k:ℝ)^9*(Z n k*(D₀ k:ℝ)^3) ≤ n := by
    rw [show 48*(D₀ k:ℝ)^9*(Z n k*(D₀ k:ℝ)^3) = 48*(D₀ k:ℝ)^12*Z n k by ring]
    have le : (D₀ k:ℝ)^12 ≤ (D₀ k:ℝ)^42 :=
      pow_le_pow_right₀ (by exact_mod_cast pos) (by decide)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (48:ℝ) ≤ 100)
      le (by positivity) (by norm_num)) z.le).trans cap
  intro J G q w x y rc
  obtain ⟨low,p⟩ := zero_correct hn hk cond sg long prices gap₀ rc.first
  exact use_second hk a p low long rc.normalized rc.divisor (rc.degree.trans j)
    rc.extra len price rc.sizes rc.short rc.second

end Backend

end
end LocalXII
