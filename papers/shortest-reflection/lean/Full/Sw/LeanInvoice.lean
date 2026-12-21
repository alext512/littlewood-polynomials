import Sw.LeanPriceSum

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

theorem allocate (s : Frame) (fee : Tag → ℕ) (np : 0 < n) (kp : 0 < k)
    (pad : 2*s.padding r ≤ n) (f : s.Q*k+s.padding r ≤ n)
    (inner : ∀ v, v ≠ s.endTag → v.2 ≤ s.m → v.1=s.P →
      50000*2^s.count v*v.1^s.bill r v ≤ k^s.count v ∧ inside ≤ fee v)
    (outer : ∀ v, Nat.Prime v.1 → idx v ≤ s.U → v.1 ≠ 2 → s.cut v.2 < v.1 → v.1 ≠ s.P →
      2*denom*idx v*4*v.1^s.bill r v ≤ n*fee v) :
    ∀ v ∈ s.fresh, CanPay s v r n (2*denom) (fee v) := by
  intro v hv
  obtain ⟨ne,g⟩ := Frame.get_fresh s v hv
  have t := Frame.flex_member s v g
  by_cases e : v.1=s.P
  · have c := inner v ne (t.2.2 e) e
    exact scaled_primary g e kp f c.1 c.2
  have b := Frame.external_one g e
  exact outside_can g e np pad (outer v t.1 t.2.1 b.1 b.2 e)

theorem invoice (h : large ≤ n) (a : budget31 r β)
    (w : 10000*frame31.Q*(2^β*scale31) ≤ 9986*n)
    (z : 10000*frame31.Q*M ≤ 9986*n) :
    PairedInvoice frame31 r n denom ceiling M price := by
  have high : r ≤ 1028812880431 := by rcases a with ⟨l,_⟩|⟨l,_⟩ <;> omega
  have pad := pad31 high h
  have np := lt_of_lt_of_le large_window.positive h
  refine ⟨price_total,⟨n-frame31.padding r, by omega,by omega,?_⟩,?_⟩
  · rw [price_end,denom,basePrice,mul_assoc]
    rw [mul_assoc] at z
    omega
  have f : frame31.Q*(2^β*scale31)+frame31.padding r ≤ n := by
    rw [mul_assoc] at w
    omega
  refine allocate frame31 price np
    (Nat.mul_pos (by positivity) (pow_pos (by decide : 0 < 31) _)) (by omega) f ?_ ?_
  · exact fun v ne l e => ⟨scaled_first ne l e a,price_inner e⟩
  · intro v p l ne o e
    rw [price_outer e]
    convert Nat.mul_le_mul_left 2 (outer_charge31 p l ne o e high h) using 1 <;> ring

theorem standard (t : PairedInvoice s r n denom R M price) :
    Invoice s r n denom R M price := by
  refine ⟨t.full,t.main,fun v hv => ?_⟩
  obtain ⟨L,u,x,b,e,y⟩ := t.rest v hv
  refine ⟨L,u,x,b,e,le_trans ?_ y⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : denom ≤ 2*denom))))

end Refinement

end
end Shortest.Frequency
