import LocalXII.ShieldJoin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
namespace Spec

variable {n k d D : ℕ} {mode : Option ℤ} {A : ℝ} {H L G : ℤ[X]} {W : ℝ[X]}

structure Result (n k : ℕ) (mode : Option ℤ) (f : ℕ → ℤ) : Prop where
  bits : ∀ i < n, Bit (f i)
  reflection : WordSpec n f mode
  exactOrder : Exactly k (pack n f)

theorem survive (hk : 0 < k) (le : D₀ k ≤ D) (p : FirstStep n k mode A H W)
    (div : (X-1:ℤ[X])^(k+1) ∣ G) {f : ℕ → ℤ} {M : ℝ}
    (l : Realized (heavy (K k)) G D n H.coeff W.coeff mode f M) :
    Result n k mode f := by
  have y : (X-1:ℤ[X])^(k+1) ∣ layers D (heavy (K k)) := by
    have h := layer_one ((by decide : 1 ≤ 2).trans ((D₀_two hk).trans le)) (heavy (K k))
    rw [heavy,Nat.totient_one,Nat.div_one] at h
    exact (pow_dvd_pow _ (k_lt hk)).trans h
  have same := (l.common.greatest _ y div).trans l.keep
  rw [pack_back p.frame.fitZ] at same
  exact ⟨l.bits,l.reflection,p.exactOrder.congr same⟩

theorem second_stage (hk : 0 < k) (le : D₀ k ≤ D) (p : FirstStep n k mode A H W)
    (rel : Signed L d) (dd : d ≤ D) (ord : (X-1:ℤ[X])^(k+1) ∣ L)
    (long : 6*D^12 ≤ n) (price : P₀ D * ((D:ℝ)^7 + logSlack (1/2)) ≤ n*(1/2:ℝ)) :
    ∃ f, Result n k mode f := by
  obtain ⟨G,gd,_⟩ := rel.gcd
  obtain ⟨f,l⟩ := theorem_four rel gd ((D₀_two hk).trans le) dd
    (second_offer hk le long _) (p.slack hk le) price
  exact ⟨f,survive hk le p (power_to_gcd gd _ ord) l⟩

end Spec

end
end LocalXII
