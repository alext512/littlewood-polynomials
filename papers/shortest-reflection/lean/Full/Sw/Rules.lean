import Sw.Estimates

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

structure Setting (L k q n G : ℕ) (T M : ℝ) : Prop where
  start : T + 2*lg L ≤ G
  step : T + (3+2*lg L) ≤ lg n
  money : 0 ≤ M
  small : M ≤ k
  basic : ∀ i ∈ band L, i ∣ q → (i:ℝ) ≤ M * charge i
  power : 2*k ≤ (T - 4*lg L)*M
  mixed : 4*lg L + 5/2*M < T
  one : 2*lg L + 2*lg L*lg L < T

variable {L k q n G d : ℕ} {μ : ℕ → ℕ} {T M : ℝ}

theorem round_bill (r : Restriction L k q n G μ) (hd : d ∈ orders L)
    (exc : base k q d < μ d) :
    let b := μ d - 1
    (G:ℝ) + b*(lg n - lg (6*max 1 b*d)) - 2*lg d ≤ below μ d + above μ L d := by
  have m := (r.pay d hd exc).trans (bill hd μ)
  dsimp only at m ⊢
  linarith

theorem stride_cost (hd : d ∈ orders L) {b : ℕ} (le : b ≤ L) :
    lg (6*max 1 b*d) ≤ 3+2*lg L := by
  obtain ⟨p,h⟩ := orders_mem.mp hd
  have w := p.trans_le h
  have s := lg_le (Nat.mul_le_mul (Nat.mul_le_mul (show 6 ≤ 2^3 by decide)
    (max_le w le)) h)
  rw [lg_mul (by positivity) w,lg_mul (by positivity) w,lg_bin] at s
  norm_num at s
  linarith

theorem spent (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (hd : d ∈ orders L) (exc : base k q d < μ d) :
    T * μ d ≤ below μ d + above μ L d := by
  have p := round_bill r hd exc
  have c := r.upper d hd
  let b := μ d - 1
  have m := stride_cost hd (show b ≤ L by unfold b; omega)
  have e := lg_le (orders_mem.mp hd).2
  have h : (μ d:ℝ) = b + (1:ℝ) := by
    exact_mod_cast (show μ d = b+1 by unfold b; omega)
  have l := mul_le_mul_of_nonneg_left (show T ≤ lg n - lg (6*max 1 b*d)
    by linarith [a.step]) (Nat.cast_nonneg b : 0 ≤ (b:ℝ))
  rw [h]
  exact le_trans (by linarith [a.start] :
    T * (b+(1:ℝ)) ≤ G + (b:ℝ)*(lg n - lg (6*max 1 b*d)) - 2*lg d) p

end
end Shortest.Frequency
