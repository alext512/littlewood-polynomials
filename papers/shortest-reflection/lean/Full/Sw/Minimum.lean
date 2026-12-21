import Sw.Compulsory

/-! The global lower bounds have no existence or analytic input. -/
namespace Shortest
open Reflection Sieve

theorem small_forced : Compulsory small 168779537 :=
  fun _ _ h _ s o => compulsory_two s o h.le

theorem lower_small {n r : ℕ} (hr : 168779537 ≤ r) {u : Word}
    (hn : 0 < n) (s : Signs n u) (o : Vanishes n r u) :
    small ≤ n ∧ (Palindrome n u → 2*small ≤ n) := by
  have P : Possible r false false n := ⟨hn,u,s,o,by simp,by simp⟩
  refine ⟨small_forced.lower hr P,fun pal => le_of_not_gt fun h => ?_⟩
  have e := small_forced.short hr h P
  subst n
  exact (small_exclusions _ s (o.lower hr)).1 pal

theorem conditional_small
    (hit : ∀ r, 168779537 ≤ r → r ≤ 168781723 → Supplied small r) :
    (∀ r, 168779537 ≤ r → r ≤ 168781723 → Reflection.Four small r) ∧
    Maximum small 168781723 := by
  obtain ⟨lo,hi⟩ := three_laws (from_layout small_layout)
  exact interval small_layout lo hi small_forced (by decide) hit

theorem large_forced : Required large 1028812373984 :=
  fun _ _ h _ s o => compulsory_eleven s (o.lower (by decide))
    (h.le.trans (Nat.mul_le_mul_right _ (by decide)))

theorem lower_large {n r : ℕ} (hr : 1028812373984 ≤ r) {u : Word}
    (hn : 0 < n) (s : Signs n u) (o : Vanishes n r u) :
    3*large ≤ n ∧ (EitherSign n u → 4*large ≤ n) := by
  have lo : 3*large ≤ n := le_of_not_gt fun h =>
    large_window.deny_short large_forced le_rfl _ hn h _ s (o.lower hr)
  refine ⟨lo,fun sym => le_of_not_gt fun h => ?_⟩
  obtain ⟨a,eq⟩ := compulsory_eleven s (o.lower (by omega))
    (h.le.trans (Nat.mul_le_mul_right _ (by decide)))
  have ub : a < 4 := Nat.lt_of_mul_lt_mul_left
    (show large*a < large*4 by rw [←eq,Nat.mul_comm large]; exact h)
  have lb : 3 ≤ a := Nat.le_of_mul_le_mul_left
    (show large*3 ≤ large*a by rw [←eq,Nat.mul_comm large]; exact lo) large_window.positive
  rw [show a=3 by omega,Nat.mul_comm large 3] at eq
  subst n
  exact large_window.deny_reflection s (o.lower hr) sym

theorem sufficient (hit : ∃ f, Signs (3*large) f ∧ Vanishes (3*large) 1028812373984 f) :
    ∃ r, 1028812373984 ≤ r ∧ r < 3*large ∧ Failure (3*large) r :=
  critical large_window large_forced le_rfl hit

theorem sufficient_exact {r : ℕ} (hr : 1028812373984 ≤ r)
    (hit : ∃ f, Signs (3*large) f ∧ Exact (3*large) r f) : Failure (3*large) r :=
  exact_at_critical large_window (fun _ hn h _ s o => large_forced _ hn h _ s (o.lower hr)) hr hit

end Shortest
