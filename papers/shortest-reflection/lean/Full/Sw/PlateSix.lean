import Sw.PlateTerm

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 600000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

open Little
variable {fee : ℕ}

def gap : ℕ := 1669*9*D/24000
def width : ℕ := 1668*9*D/24000
def ninth : ℕ := 3950000000000

theorem grid24 :
    0 < width ∧ 0 < gap ∧ 24*(729*gap) ≤ small ∧
    frame3.padding (H+1)+729*width ≤ 729*gap := by
  refine ⟨?_,?_,le_trans ?_ smallProof.1,?_⟩ <;> decide +kernel

theorem bill24 :
    denom*729*9996*(2*(2*3^(8+347333))) ≤ 729*width*gap^8*3^8*8631546*ninth := by
  decide +kernel

theorem sixth_numbers (v : Tag) (a : v = tag 3 5) :
    v.1 = 3 ∧ idx v = 729 ∧ frame3.start v = 8 ∧ frame3.bill H v = 347333 := by
  subst v
  decide +kernel

theorem sixth_panel (hv : v ∈ s.flex) (h : Wide s v H G F)
    (data : v.1=3 ∧ idx v=729 ∧ s.start v=8 ∧ s.bill H v=347333)
    (fit : s.padding (H+1) = frame3.padding (H+1))
    (low : ninth ≤ fee) :
    Nonempty (Term s v (H+1) small denom fee G) := by
  obtain ⟨p,d,e,b⟩ := data
  have mem := (mem_filter.mp hv).1
  have g : ∀ i, |F.coeff i| ≤ ((2*3^(8+347333):ℕ):ℤ) := by
    intro i
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    simpa only [e,p,b,Nat.cast_ofNat] using h.peak i
  have l := Represent.padded (Frame.member.mp mem).1 (h.len.trans_le (Nat.totient_le _)) g
  obtain ⟨x,y,z,t⟩ := grid24
  refine panel (p:=3^8) mem l (by rw [←Frame.full_step hv,e]) (H+1) ?_ (Nat.mul_pos
    (by decide : 0 < 729) x) y (by decide) (by rwa [d]) (by rwa [fit,d]) ?_
  · rw [Nat.cast_pow,map_pow]
    simpa only [p,e] using h.hit
  rw [d]
  exact bill24.trans (Nat.mul_le_mul_left _ low)

end Refinement

end
end Shortest.Frequency
