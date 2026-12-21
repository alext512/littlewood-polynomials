import Sw.PlateLast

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

open Rays
variable {x : Word}

theorem two_orders {pay : Tag → ℕ} (u : 6 < s.m)
    (j : ℕ → ℕ) (g : ℕ → ℕ)
    (a : Nonempty (SiteTerm s (tag s.P 6) r small denom j G))
    (b : Nonempty (SiteTerm s s.endTag r small denom g G))
    (c : ∀ i, j i + g i ≤ pay (tag s.P 6) + pay s.endTag)
    (d : ∀ v ∈ s.fresh.erase (tag s.P 6), Nonempty (Term s v r small denom (pay v) G)) :
    Nonempty (Portion s r small denom s.flex pay G) :=
  two_sites (before_last u) a b c d

theorem late_portion (h : Rounded small F) :
    Nonempty (Portion frame3 (H+1) small denom frame3.flex account F) :=
  two_orders (s:=frame3) (r:=H+1) (pay:=account) (G:=F) (by decide) jet_fee primary_fee
    (late_jet h) (late_primary h) account_sites (late_rest _ rfl h.done)

theorem lower_portion {I : Finset Tag} {pay : Tag → ℕ}
    (T : Portion s (r+1) n denom I pay F) (hr : k ≤ r) :
    ∃ B : Portion s k n denom I pay F, (X-1)^(k+1) ∣ B.Z :=
  ⟨⟨T.Z,T.cost,T.positive,T.len,T.flat,(pow_dvd_pow _ (hr.trans (Nat.le_succ _))).trans T.first,
    T.others,T.target⟩,(pow_dvd_pow _ (Nat.succ_le_succ hr)).trans T.first⟩

theorem prepared (hr : r ≤ H) :
    ∃ a : Matched frame3 r small denom narrowFee main,
      Paired small H a.A ∧ (X-1)^(r+1) ∣ a.Z := by
  obtain ⟨F,z⟩ := rounded
  obtain ⟨T⟩ := late_portion z
  obtain ⟨V,hV⟩ := lower_portion T hr
  have h := z.left
  have b : frame3.beginning r ∣ F := (mul_dvd_mul_right (pow_dvd_pow _ hr) _).trans h.start
  exact ⟨⟨F,V.Z,V.cost,V.positive,h.odd,h.len,V.len,b,h.endHit,V.matching b,
    fun i => (V.flat i).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast account_total)
      V.positive.le)⟩,z.paired,hV⟩

end Refinement

end
end Shortest.Frequency
