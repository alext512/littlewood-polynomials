import Arithmetic.RowNumber

/-! Fast certified early exits. No change to either decision on the domain
of the tests, including small lengths. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {m n k : ℕ} {r : Bool}

def screen (m n k : ℕ) (r inner : Bool) : Bool :=
  if possible m n k then
    if inner then decide (fullRows m k < n) && fullTest m n k r true
    else decide (k = 1) || fullTest m n k r false
  else false

def decideRequest (n k : ℕ) (r : Bool) : Option Bool :=
  if 4 ≤ n ∧ 0 < k then
    let m := Nat.log 2 n
    if screen m n k r false then
      if screen m n k r true then some true else none
    else some false
  else none

def checkLength (n : ℕ) : Bool :=
  decide (4 ≤ n) && ((decideRequest n 1 false).isNone || scan (fun i =>
    (decideRequest n (i+1) false).isNone || (decideRequest n (i+1) true).isNone)
      (2*(Nat.log 2 n)^2))

theorem screen_eq (hm : 2 ≤ m) (hn : InBlock m n) (inside : Bool) :
    screen m n k r inside = fullTest m n k r inside := by
  by_cases h : possible m n k = true
  · rw [screen,if_pos h]
    cases inside
    · by_cases hk : k = 1
      · subst k
        simp [(outer hm hn).mpr (one_outer hm hn h r)]
      simp [hk]
    · by_cases hlt : fullRows m k < n
      · simp [hlt]
      have hx := mt (inner (r:=r) hm hn).mp (high_no_inner hm hn (le_of_not_gt hlt))
      simp [hlt,hx]
  rw [screen,if_neg h]
  symm
  apply Bool.eq_false_iff.mpr
  cases inside
  · exact mt (outer hm hn).mp (fun ho => h (possible_of_box hm hn ho))
  exact mt (inner hm hn).mp (fun hi => h (possible_of_box hm hn hi))

theorem decideRequest_eq (n k : ℕ) (r : Bool) : decideRequest n k r = answer n k r := by
  by_cases h : 4 ≤ n ∧ 0 < k
  · have hm : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h.1
    have hb : InBlock (Nat.log 2 n) n := block_log (by omega)
    simp only [decideRequest,answer,if_pos h,screen_eq hm hb]
  simp only [decideRequest,answer,if_neg h]

theorem checkLength_eq (n : ℕ) : checkLength n = flagged n := by
  rw [checkLength]
  simp only [decideRequest_eq]
  by_cases hn : 4 ≤ n
  · by_cases hh : answer n 1 false = none
    · have h := (flagged_exact hn).mpr ⟨1,by omega,false,hh⟩
      simp [hh,hn,h]
    have he : (answer n 1 false).isNone = false :=
      Bool.eq_false_iff.mpr (mt Option.isNone_iff_eq_none.mp hh)
    simp only [he,Bool.false_or,flagged]
  simp [hn,flagged]

theorem decides (n k : ℕ) (r : Bool) (hn : 4 ≤ n) (hk : 0 < k) :
    let m := Nat.log 2 n
    (decideRequest n k r = some true ↔ Inner m n k r) ∧
    (decideRequest n k r = some false ↔ ¬ Outer m n k r) ∧
    (decideRequest n k r = none ↔ Outer m n k r ∧ ¬ Inner m n k r) := by
  have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hn
  have hb := block_log (show 0 < n by omega)
  rw [decideRequest_eq]
  exact ⟨yes_iff hm hb hk,no_iff hm hb hk,unknown_iff hm hb hk⟩

end Arithmetic.Machine
