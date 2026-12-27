import LocalXII.FullQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Spec
variable {k w : ℕ} {x y : Data} {J : ℤ[X]}
theorem valid (s : RightSign mode k) : ∀ σ, mode = some σ → Bit σ := by
  intro σ e
  rw [s σ e]
  rcases Nat.even_or_odd k with q|q
  · exact Or.inl q.neg_one_pow
  · exact Or.inr q.neg_one_pow

theorem E_budget (hk : 0 < k) (s : Setup n k mode L J G u w x y) (sg : RightSign mode k)
    (low : Reduced n (D₀ k) x) (high : Reduced n (max (D₀ k) L.natDegree) y)
    (size : 100*(max (D₀ k) L.natDegree)^7 ≤ n) :
    let D := max (D₀ k) L.natDegree
    let a := totalDiv (D₀ k) n x.logs
    let b := totalDiv D n y.logs
    let cost := shiftBits (D₀ k) n + shiftBits D n
    StoredQ (D₀ k) n mode x (initialBits n k) (shiftBits (D₀ k) n) a ∧
    StoredQ D n mode y (laterBits D n k) cost (a*b) ∧
    ∀ j ≤ n, SignReserve.Short (max (interim D n k) (laterBits D n k+mapBits D n)+1+cost)
      (update G mode y n D j (feedback G n k mode x j)) := by
  let D := max (D₀ k) L.natDegree
  have sm := (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (le_max_left (D₀ k) L.natDegree) 7)).trans size
  have rank : J.natDegree ≤ D := s.degree.trans (le_max_right _ _)
  have f := zero_bound hk sm (valid sg) low s.first
  have g := second_bound hk (le_max_left _ _) size (valid sg) s.normalized s.divisor
    rank low high f s.second
  obtain ⟨p,r,cap,hx,hy,all⟩ := two_runs hk s low high size
  have out := StoredQ.mk g (Nat.mul_pos p r) cap hy
  refine ⟨⟨f,p,(book_divisor low.small sm).2,hx⟩,out,fun j le =>
    written (Nat.mul_pos p r) cap ?_ (all j le)⟩
  have start := feedback_cost s.normalized s.divisor rank low sm f le
  have last := (out.read_bits s.normalized s.divisor rank high size le).2
  exact fun i => cost_add ((start i).trans (cheaper (le_max_left _ _)))
    ((last i.val).trans (cheaper (le_max_right _ _)))

end Cost

end
end LocalXII
