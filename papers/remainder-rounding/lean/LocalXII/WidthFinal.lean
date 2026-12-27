import LocalXII.WidthArray

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

open Cost Resources Direct

def kind (k : ℕ) (r : Bool) : Option ℤ := if r then some ((-1:ℤ)^k) else none

def result (A : ℝ) (n k : ℕ) (L : ℤ[X]) (c e : ℕ) :=
  ∀ (H : ℤ[X]) (W : ℝ[X]) (r : Bool), XII.Common n k H W (1-allowance A n k) →
    Meets r n k H.coeff →
    let mode := kind k r
    let T := H %ₘ modulus n k
    let R := assemble n k L T mode (paid A n k)
    Bits (mapBits (length k) n) T ∧ bench A n k L mode H c ∧
    total c n k A ≤ (n+2)^e ∧ XII.Littlewood n R ∧ XII.OrderEq k R ∧
    R %ₘ modulus n k = T ∧ (if r then Mirror n k R.coeff else XII.Neither n R)

theorem measured_pass {c e : ℕ} (batch : Batch c e) (h : Mild n k A) (even : Even n)
    (room : paid A n k ≤ n) (p : StringAt k L) : result A n k L c (3*e) := by
  intro H W r test hr
  have pair : ∃ U, XII.Common n k H U (1-allowance A n k) ∧
      PairSpec n H.coeff U.coeff (kind k r) := by
    cases r with
    | false => exact ⟨W,test,trivial⟩
    | true =>
      have sym := hr rfl
      obtain ⟨t,re⟩ := test.symmetrize h.toRange sym
      have unit : Bit ((-1:ℤ)^k) := by
        rcases Nat.even_or_odd k with q|q
        · exact Or.inl q.neg_one_pow
        · exact Or.inr q.neg_one_pow
      exact ⟨_,t,unit,even,sym,re⟩
  obtain ⟨U,t,d⟩ := pair
  obtain ⟨bill,work⟩ := measured batch h room p t d
  have sg : RightSign (kind k r) k := by
    cases r
    · exact fun _ z => nomatch z
    · exact fun _ z => (Option.some.inj z).symm
  obtain ⟨ok,ex,keep,ref⟩ := constructed h p t sg bill
  refine ⟨?_,bill,work,ok,ex,keep,?_⟩
  · have g := greatest_spec p.signed
    have sz := (natDegree_le_of_dvd (preserves h.toRange p g).1 g.monic.ne_zero).trans
      ((g.rank p.signed).2.trans p.small)
    have idF : layers (length k) (XII.copies n k) = modulus n k :=
      (covered h.toRange).finite_product.symm
    rw [← idF] at sz
    have cap := short_test h.npos (products _ sz) bill.2.1
    rwa [pack_back test.gradeZ,idF] at cap
  · cases r <;> exact ref

/-- Eventual Part A range, with a single relation chosen before the window
constant and before n, and a polynomial charge on the full array. -/
theorem constructive :
    ∃ c e : ℕ, ∃ A : ℝ, Cheb A ∧ ∃ q : ℕ → ℤ[X], (∀ k : ℕ, 0 < k → StringAt k (q k)) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → Even n → InWindow C n k →
        0 < allowance A n k ∧ allowance A n k ≤ 1 ∧
        allowance A n k ≤ (2*(k:ℝ))^degree A * (4 * Real.log n) / n ∧
        result A n k (q k) c e := by
  obtain ⟨A,ha⟩ := cheb_exists
  have strings (k : ℕ) : ∃ L, 0 < k → StringAt k L := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact ⟨0,fun h => False.elim (Nat.lt_irrefl _ h)⟩
    obtain ⟨L,hL⟩ := one_string hk
    exact ⟨L,fun _ => hL⟩
  choose q hq using strings
  obtain ⟨c,e,b⟩ := some_batch
  refine ⟨c,3*e,A,ha,q,hq,?_⟩
  intro C hc
  filter_upwards [window hc ha] with n hn k hk he hw
  obtain ⟨h,room,le⟩ := hn k hk hw
  exact ⟨allowance_pos _ h.npos hk,allowance_one h.npos room,le,measured_pass b h he room (hq k hk)⟩

end Inner

end
end LocalXII
