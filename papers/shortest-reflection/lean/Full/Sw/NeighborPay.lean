import Sw.NeighborWeight

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

open Real

theorem translate (pd : 0 < d) (b : ℕ) :
    (lg n - lg (6*max 1 b*d))*log 2 =
      log n - log (6*(max 1 b:ℕ)) - log d := by
  rw [lg_mul (by positivity) pd,lg,lg,lg,Nat.cast_mul,Nat.cast_ofNat,
    sub_mul,add_mul,div_mul_cancel₀ _ log2pos.ne',div_mul_cancel₀ _ log2pos.ne',
    div_mul_cancel₀ _ log2pos.ne']
  ring

theorem payment (h : Tight (orders L) L a m μ)
    (hd : d ∈ orders L) (hp : Nat.Prime p) (eq : d = p^(j+1)) (ne : m d < μ d)
    (ic : Integral (act (fieldP (orders L) m) a))
    (bound : Bound n a ((2^G)⁻¹)) (wide : 12*L^4 ≤ n)
    (gap : H + log d ≤ G*log 2) :
    let b := μ d - 1
    H + (b:ℝ)*(log n - log (6*(max 1 b:ℕ))) - μ d*log d ≤
      total L d μ / d.totient := by
  have z := (mul_le_mul_of_nonneg_right
    (compare h hd hp eq ne ic bound wide) log2pos.le).trans (total_bound hd μ)
  have pd := (orders_mem.mp hd).1
  dsimp only at z ⊢
  rw [sub_mul,add_mul,mul_assoc _ (lg n - _),translate pd,lg,div_mul_cancel₀ _ log2pos.ne'] at z
  have e : (μ d:ℝ) = ((μ d-1:ℕ):ℝ)+1 := by exact_mod_cast (show μ d = μ d-1+1 by omega)
  rw [e]
  linarith only [z,gap]

end Neighbor

end
end Shortest.Frequency
