import LocalXII.PassingD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

def service (n k : ℕ) (L : ℤ[X]) (δ : ℝ) :=
  ∀ (H : ℤ[X]) (W : ℝ[X]) (r : Bool), XII.Common n k H W (1-δ) →
    Meets r n k H.coeff →
    ∃ G R : ℤ[X], GcdOf L L.natDegree G ∧ XII.Littlewood n R ∧ XII.OrderEq k R ∧
      R %ₘ modulus n k = H %ₘ modulus n k ∧
      (if r then Mirror n k R.coeff else XII.Neither n R)

theorem precise (h : Mild n k A) (even : Even n) (room : paid A n k ≤ n)
    (p : StringAt k L) : service n k L (allowance A n k) :=
  fun _ _ _ test hm => final_pass h even room p test hm

theorem positive :
    ∃ A : ℝ, Cheb A ∧ ∃ q : ℕ → ℤ[X], (∀ k : ℕ, 0 < k → StringAt k (q k)) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → Even n → InWindow C n k →
        0 < allowance A n k ∧ allowance A n k ≤ 1 ∧
        allowance A n k ≤ (2*(k:ℝ))^degree A * (4 * Real.log n) / n ∧
        service n k (q k) (allowance A n k) := by
  obtain ⟨A,ha⟩ := cheb_exists
  have strings (k : ℕ) : ∃ L, 0 < k → StringAt k L := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact ⟨0,fun h => False.elim (Nat.lt_irrefl _ h)⟩
    obtain ⟨L,hL⟩ := one_string hk
    exact ⟨L,fun _ => hL⟩
  choose q hq using strings
  refine ⟨A,ha,q,hq,?_⟩
  intro C hc
  filter_upwards [window hc ha] with n hn k hk he hw
  obtain ⟨h,room,le⟩ := hn k hk hw
  exact ⟨allowance_pos _ h.npos hk,allowance_one h.npos room,le,precise h he room (hq k hk)⟩

end Inner

end
end LocalXII
