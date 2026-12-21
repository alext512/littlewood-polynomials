import Sw.PlateDelay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 200000

variable {v : Tag} {p i j d k n r a b c m t W M D R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

theorem panel_bound (h : Pulse s v r W M F) (hp : 0 < W)
    (sep : s.padding r + W ≤ idx v*k)
    (pay : D*idx v*9996*M ≤ W*k^8*p*8631546*R) (i : ℕ) :
    (D:ℤ)*|(stencil plate (X^(idx v*k))*h.Z).coeff i| ≤
      (k:ℤ)^8*h.cost*p*8631546*R := by
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < W by exact_mod_cast hp)
  have f : (D:ℤ)*idx v*9996*M ≤ W*(k:ℤ)^8*p*8631546*R := by exact_mod_cast pay
  have hc := h.positive
  have j := stencil_cap (h.len.trans_le sep) (h.cost*(idx v)*M) (by positivity) h.flat plate_upper i
  calc
    _ ≤ D*(h.cost*(idx v)*M*9996) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left j (by positivity)
    _ = h.cost*(D*(idx v)*9996*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f hc.le
    _ = _ := by ring

theorem panel (hv : v ∈ s.tests) (h : Represent v F M)
    (eq : s.count v = 8+1) (r : ℕ)
    (hit : factor v ^ s.count v ∣ C (p:ℤ)*G - (X^(idx v)-1)^8*F)
    (pos : 0 < W) (pk : 0 < k) (pp : 0 < p)
    (size : 24*(idx v*k) ≤ n) (sep : s.padding r + W ≤ idx v*k)
    (pay : D*idx v*9996*M ≤ W*k^8*p*8631546*R) :
    Nonempty (Term s v r n D R G) := by
  obtain ⟨z⟩ := h.pulse hv r pos
  have hc := z.positive
  refine ⟨⟨_,(k:ℤ)^8*z.cost*p*8631546,by positivity,?_,
    panel_bound z pos sep pay,?_,?_,plate_delay hv z eq hit k⟩⟩
  · have pn := (Nat.mul_pos (by decide : 0 < 24) (Nat.mul_pos (idx_pos hv) pk)).trans_le size
    let Y := stencil plate ((X:ℤ[X])^(idx v*k))*z.Z
    change Y.natDegree < n
    by_contra! h
    have e : Y ≠ 0 := by intro e; rw [e,natDegree_zero] at h; omega
    apply leadingCoeff_ne_zero.mpr e
    exact stencil_stop (z.len.trans_le sep) (by rw [plate_data.1]; exact size.trans h)
  · exact dvd_mul_of_dvd_right z.first _
  · intro w hw ne
    exact dvd_mul_of_dvd_right (z.others w hw ne) _

end Refinement

end
end Shortest.Frequency
