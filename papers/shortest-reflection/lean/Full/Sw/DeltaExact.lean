import Sw.DeltaPeak

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

def height (s : Frame) (v : Tag) (r : ℕ) :=
  s.bill r v + (v.2+1)*s.start v

def atSite (n : ℕ) (A : ℤ[X]) (v : Tag) (b i : ℕ) :=
  Fibers.project v.1 (v.1^v.2) (Fibers.integral (Shortest.row n A.coeff b (idx v))) i

theorem paper_34_63 (hv : v ∈ s.flex) (h : Wide s v r A F)
    (l : A.natDegree < n) (hi : i < idx v) :
    ‖atSite n A v (s.start v) i‖ ≤ 4*((s.start v).factorial:ℝ)*v.1^height s v r := by
  have hp := (Frame.flex_member s v hv).1
  have e : idx v = v.1*v.1^v.2 := by rw [idx,pow_succ']
  rw [atSite,e,free_project hv h l rfl rfl (e ▸ hi)]
  let b := s.start v
  let j := v.2
  let p := v.1
  let g : ℕ := b.factorial*p^(j*b)
  have f : ∀ x < p*p^j, ‖Fibers.integral (fun t => (b.factorial:ℤ)*p^(j*b)*F.coeff t) x‖ ≤
      (g:ℝ) * (2*(p:ℝ)^(b+s.bill r v)) := by
    intro x _
    rw [Fibers.integral,Complex.norm_intCast]
    have y : |(b.factorial:ℤ)*p^(j*b)*F.coeff x| ≤ (g:ℤ)*(2*(p:ℤ)^(b+s.bill r v)) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b.factorial:ℤ)*p^(j*b))]
      simpa only [g,Nat.cast_mul,Nat.cast_pow] using
        mul_le_mul_of_nonneg_left (h.peak x) (Int.ofNat_nonneg g)
    exact_mod_cast y
  apply (Fibers.proj_bound hp.pos (e ▸ hi) f).trans
  dsimp only [g,p,j,b,height]
  rw [Nat.cast_mul,Nat.cast_pow,add_mul,one_mul,pow_add,pow_add,pow_add]
  exact le_of_eq (by ring)

end Adjustments

end
end Shortest.Frequency
