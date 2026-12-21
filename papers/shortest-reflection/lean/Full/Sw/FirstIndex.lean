import Sw.Flexible31

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f : Word} {a b : Bool}

def showUntil (s : ℕ) := if s ≤ 6 then 11 else 23
def First (pay : ℕ → ℕ) (s : ℕ) (j : ℕ) :=
  Least (fun h => 0 < h ∧ s ≤ pay h) j

theorem upper_index (t : s < 31) (r : ℕ) (b : Bool) :
    ∃ i, 0 < i ∧ i ≤ showUntil s ∧ s ≤ score i r b ∧ s ≤ freeScore i := by
  by_cases u : s ≤ 6
  · have e : 6 ≤ score 3 r b := by
      unfold score
      split_ifs <;> decide
    exact ⟨3,by decide,by unfold showUntil; split <;> decide,le_trans u e,
      le_trans u (by decide)⟩
  have e : 30 ≤ score 23 r b := by
    unfold score
    split_ifs <;> decide
  exact ⟨23,by decide,by rw [showUntil,if_neg u],le_trans (by omega) e,
    le_trans (by omega : s ≤ 30) (by decide)⟩

theorem first_exists {pay : ℕ → ℕ} (u : ∃ i, 0 < i ∧ i ≤ showUntil s ∧ s ≤ pay i) :
    ∃ i, First pay s i ∧ i ≤ showUntil s := by
  classical
  obtain ⟨j,hj,b,h⟩ := u
  have h0 : ∃ i, 0 < i ∧ s ≤ pay i := ⟨j,hj,h⟩
  exact ⟨Nat.find h0,⟨Nat.find_spec h0, fun _ => Nat.find_min' h0⟩,
    le_trans (Nat.find_min' h0 (show 0 < j ∧ s ≤ pay j from ⟨hj,h⟩)) b⟩

theorem compulsory (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (sg : Signs n f) (ho : Vanishes n (wide_order s ρ) f)
    (bnd : n ≤ showUntil s * large) : large ∣ n := by
  rw [showUntil] at bnd
  split at bnd
  · exact compulsory_eleven sg (ho.lower (order_range q st l).1) bnd
  exact compulsory_long sg (ho.lower (by unfold wide_order; omega)) bnd

theorem from_first {pay : ℕ → ℕ} {P : ℕ → Prop} (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (v : First pay s i) (j : i ≤ showUntil s)
    (spec : ∀ h, 0 < h → (P (h*large) ↔ s ≤ pay h))
    (ord : ∀ n, P n → 0 < n ∧ ∃ f, Signs n f ∧ Vanishes n (wide_order s ρ) f) :
    Least P (i*large) := by
  refine ⟨(spec i v.1.1).mpr v.1.2,?_⟩
  intro n hn
  by_contra x
  obtain ⟨p,g,sg,o⟩ := ord n hn
  obtain ⟨h,e⟩ := compulsory q st l sg o ((le_of_not_ge x).trans (Nat.mul_le_mul_right _ j))
  rw [Nat.mul_comm] at e
  subst n
  have hp := Nat.pos_of_mul_pos_right p
  have := v.2 h ⟨hp,(spec h hp).mp hn⟩
  exact x (Nat.mul_le_mul_right _ this)

theorem requested_of (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (lines : ∀ h, 0 < h → GridLine h) (b : Bool) :
    ∃ i, First (fun h => score h (wide_order s ρ) b) s i ∧
        Requested (wide_order s ρ) b (i*large) := by
  obtain ⟨j,hj,w,e,_⟩ := upper_index st (wide_order s ρ) b
  obtain ⟨i,p,u⟩ := first_exists (pay:=fun h => score h (wide_order s ρ) b)
    ⟨j,hj,w,e⟩
  refine ⟨i,p,?_⟩
  constructor
  all_goals
    refine from_first q st l p u (fun h hp => by_score hp q st l (lines h hp)) ?_
    rintro n ⟨np,g,sg,o,_⟩
    exact ⟨np,g,sg,o⟩

theorem flexible_of (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (lines : ∀ h, 0 < h → GridLine h) :
    ∃ i, First freeScore s i ∧ Least (Flexible (wide_order s ρ)) (i*large) := by
  obtain ⟨j,hj,w,_,e⟩ := upper_index st (wide_order s ρ) false
  obtain ⟨i,p,u⟩ := first_exists (pay:=freeScore) ⟨j,hj,w,e⟩
  refine ⟨i,p,from_first q st l p u (fun h hp => free_criterion hp q st l (lines h hp)) ?_⟩
  rintro n ⟨np,g,sg,o,_⟩
  exact ⟨np,g,sg,o⟩

end
end Shortest.Frequency
