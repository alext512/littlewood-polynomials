import LocalXII.NormalizeE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
namespace Spec

variable {n k d D q w : ℕ} {mode : Option ℤ} {A A₂ : ℝ} {G L : ℤ[X]}

theorem finite_signs (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : 100*(D₀ k)^7 ≤ n)
    (prices : Offer (b n k) (heavy (K k)) (D₀ k) n A)
    (gap : 48*(D₀ k:ℝ)^9*A ≤ n)
    (rel : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (le : D₀ k ≤ D)
    (ord : (X-1:ℤ[X])^(k+1) ∣ L)
    (long₂ : 100*D^7 ≤ n) (prices₂ : Offer (heavy (K k)) (LocalXII.spectrum G) D n A₂)
    (gap₂ : 48*(D:ℝ)^9*A₂ ≤ n*(1/2:ℝ)) (s : Sizes d q w (1/2)) (enough : 4*w ≤ n) :
    ∃ f, Result n k mode f := by
  obtain ⟨H,W,p⟩ := first_stage hn hk cond sg long prices gap
  obtain ⟨f,l⟩ := round_explicit rel c dd long₂ gap₂ s enough prices₂ (p.slack hk le)
  exact ⟨f,survive hk le p (power_to_gcd c _ ord) l⟩

theorem finite_raw (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (sg : RightSign mode k) (long : 100*(D₀ k)^7 ≤ n)
    (prices : Offer (b n k) (heavy (K k)) (D₀ k) n A)
    (gap : 48*(D₀ k:ℝ)^9*A ≤ n)
    (rel : Relation L (k+1)) (dd : L.natDegree ≤ D) (le : D₀ k ≤ D)
    (long₂ : 6*D^12 ≤ n) (price : P₀ D * ((D:ℝ)^7 + logSlack (1/2)) ≤ n*(1/2:ℝ)) :
    ∃ f, Result n k mode f := by
  obtain ⟨J,_,_,r,length,ord⟩ := rel.normal
  obtain ⟨_,_,p⟩ := first_stage hn hk cond sg long prices gap
  exact second_stage hk le p r (length.trans dd) ord long₂ price

end Spec

end
end LocalXII
