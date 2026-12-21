import Sw.NeighborDeduce

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

structure Grid (L k q n G : ℕ) (a : Seq ℂ) (μ : ℕ → ℕ) : Prop where
  tight : Tight (orders L) L a (base k q) μ
  ic : Integral (act (fieldP (orders L) (base k q)) a)
  size : Bound n a ((2^G)⁻¹)
  wide : 12*L^4 ≤ n

theorem Grid.rule (g : Grid L k q n G a μ) : Restriction L k q n G μ :=
  restrict g.tight g.wide g.size g.ic

theorem binary_min (l : 2^b ≤ n) : (b:ℝ) ≤ lg n :=
  (lg_bin _).ge.trans (lg_le l)

theorem Grid.rate {floor slope : ℝ} (g : Grid (2^t) k q n G a μ)
    (hd : d ∈ orders (2^t)) (hp : Nat.Prime p) (eq : d = p^(j+1))
    (ne : base k q d < μ d) (len : 2^b ≤ n)
    (gap : H + (t:ℝ)*Real.log 2 ≤ G*Real.log 2)
    (floor' : floor + (t:ℝ)*Real.log 2 ≤ H)
    (step : floor ≤ slope) (rise : slope + 2 + 2*(t:ℝ)*Real.log 2 ≤ b*Real.log 2) :
    Target (2^t) n d μ H floor slope := by
  obtain ⟨pd,h⟩ := orders_mem.mp hd
  have b1 := upper_log h
  have b2 := log_term (μ d-1) ((Nat.sub_le _ _).trans (g.rule.upper d hd))
  refine deduce pd (Nat.zero_lt_of_lt ne) (by linarith only [floor',b1]) step
    (by linarith only [b1,b2,rise,lower_log len]) ?_
  exact payment g.tight hd hp eq ne g.ic g.size g.wide (by linarith only [gap,b1])

theorem small_rules (g : Grid (2^62) k 1 n 30400 a μ) :
    Restriction (2^88) k 1 n 30400 (widen (2^62) μ) :=
  enlarge g.rule (by decide) (by decide) (by decide)

theorem small_range (g : Grid (2^62) k 1 n 30400 a μ)
    (lo : 0 < k) (hi : k ≤ 168781724) (len : 2^61181 ≤ n) :
    Limits (2^62) k (2^17) (2^18) 3 (3^8) cut3 μ := by
  have l := plain_limits lo hi (by simpa using binary_min len) (small_rules g)
  refine ⟨by simpa [widen] using l.fixed,?_⟩
  intro d hd live
  have b := (mem_band.mp hd).2
  have t := l.test d (mem_band.mpr ⟨(mem_band.mp hd).1,b.trans (by decide)⟩)
  simp only [widen,if_pos b] at t
  exact t live

end Neighbor

end
end Shortest.Frequency
