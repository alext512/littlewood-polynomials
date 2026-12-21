import Sw.PlateLower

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

theorem late_wide (hv : v ∈ s.flex) (h : Wide s v r G F)
    (pos : 0 < W) (pk : 0 < k)
    (size : s.start v*(idx v*k)+(s.padding (r+1) + W) ≤ n)
    (pay : 2*denom*(idx v)*2^s.start v*2*v.1^s.bill r v ≤ W*k^s.start v*R) :
    Nonempty (Term s v (r+1) n denom R G) := by
  have mem := (mem_filter.mp hv).1
  have hp := (Frame.member.mp mem).1
  have g : ∀ i, |F.coeff i| ≤ ((2*v.1^(s.start v+s.bill r v):ℕ):ℤ) := by
    intro i; rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; exact h.peak i
  have l := Represent.padded hp (h.len.trans_le (Nat.totient_le _)) g
  apply l.term (p:=v.1^s.start v) mem (Frame.full_step hv).symm (r+1)
      (by rw [Nat.cast_pow,map_pow]; exact h.hit) pos pk (pow_pos hp.pos _) size
  rw [pow_add]
  convert Nat.mul_le_mul_right (v.1^s.start v) pay using 1 <;> ring



def narrowFee : ℕ := 931000000000000

def account (v : Tag) :=
  (if v=frame3.endTag then sharedRate else 0)+
  (if v=tag 3 5 then ninth else 0)+
  (if v=tag 42433 0 then 1500000000000 else 0)+
  (if v=tag 42437 0 then 1500000000000 else 0)+
  (if v.1=frame3.P then 10000000000 else 0)+
  (if adjacent v then 10000000000 else 0)+65536

theorem account_total_at (I : Finset Tag) (a : I.card ≤ 2^18)
    (b : (I.filter fun v => v.1=frame3.P).card ≤ 8) :
    (∑ v ∈ I, account v) ≤ narrowFee := by
  unfold account
  simp only [sum_add_distrib]
  rw [←sum_filter (p:=fun v : Tag => v.1=frame3.P),←sum_filter (p:=adjacent),
      sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have z : (I.filter fun v => adjacent v).card ≤ 63 := near_card I
  have c := single_charge I frame3.endTag sharedRate
  have d := single_charge I (tag 3 5) ninth
  have e := single_charge I (tag 42433 0) 1500000000000
  have f := single_charge I (tag 42437 0) 1500000000000
  unfold sharedRate narrowFee ninth at *
  omega

theorem account_total : (∑ v ∈ frame3.flex, account v) ≤ narrowFee :=
  account_total_at _ ((card_le_card (filter_subset _ _)).trans frame3.card) (special_card frame3)

theorem account_sites (i : ℕ) :
    jet_fee i+primary_fee i ≤ account jetTag + account frame3.endTag :=
  le_trans (merge_fee i) (by decide +kernel)


theorem account_regular (h : v ≠ tag 3 5) : account v = tariff v := by
  rw [account,tariff,if_neg h,if_neg h]

end Refinement

end
end Shortest.Frequency
