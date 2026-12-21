import Arithmetic.RunTest
import Arithmetic.Paper

/-! One three-way decision for each request and a single finite test for
exceptional lengths. The status outside the specified domain is unknown. -/
namespace Arithmetic.Machine
open Finset Polynomial

open Paper

def answer (n k : ℕ) (r : Bool) : Option Bool :=
  if 4 ≤ n ∧ 0 < k then
    let m := Nat.log 2 n
    if fullTest m n k r false then
      if fullTest m n k r true then some true else none
    else some false
  else none

def flagged (n : ℕ) : Bool :=
  decide (4 ≤ n) && scan (fun i =>
    (answer n (i+1) false).isNone || (answer n (i+1) true).isNone)
      (2*(Nat.log 2 n)^2)

variable {m n k : ℕ} {r : Bool}

theorem unknown_iff (hm : 2 ≤ m) (hn : InBlock m n) (hk : 0 < k) :
    answer n k r = none ↔ Outer m n k r ∧ ¬Inner m n k r := by
  have hl : 4 ≤ n := (block_mono hm).trans hn.1
  have he : Nat.log 2 n = m := hn.log_eq
  rw [answer,if_pos ⟨hl,hk⟩,he]
  dsimp only
  rw [← outer hm hn,← inner hm hn]
  split_ifs <;> simp_all

theorem yes_iff (hm : 2 ≤ m) (hn : InBlock m n) (hk : 0 < k) :
    answer n k r = some true ↔ Inner m n k r := by
  have hl : 4 ≤ n := (block_mono hm).trans hn.1
  have he : Nat.log 2 n = m := hn.log_eq
  rw [answer,if_pos ⟨hl,hk⟩,he]
  dsimp only
  by_cases h : Inner m n k r
  · rw [if_pos ((outer hm hn).mpr (inner_outer h)),if_pos ((inner hm hn).mpr h)]
    exact iff_of_true rfl h
  rw [if_neg (mt (inner hm hn).mp h)]
  split <;> simp [h]

theorem no_iff (hm : 2 ≤ m) (hn : InBlock m n) (hk : 0 < k) :
    answer n k r = some false ↔ ¬ Outer m n k r := by
  have hl : 4 ≤ n := (block_mono hm).trans hn.1
  have he : Nat.log 2 n = m := hn.log_eq
  rw [answer,if_pos ⟨hl,hk⟩,he]
  dsimp only
  rw [← outer hm hn]
  split_ifs <;> simp_all

theorem flagged_iff (hm : 2 ≤ m) (hn : InBlock m n) :
    flagged n = true ↔ Gap m n := by
  have hl : 4 ≤ n := (block_mono hm).trans hn.1
  have he : Nat.log 2 n = m := hn.log_eq
  simp only [flagged,Bool.and_eq_true,decide_eq_true_iff,and_iff_right hl,he,scan_iff,
    Bool.or_eq_true,Option.isNone_iff_eq_none,gap_iff hm hn]
  constructor
  · rintro ⟨i,_,h|h⟩
    · exact ⟨i+1,by omega,false,(unknown_iff hm hn (by omega)).mp h⟩
    · exact ⟨i+1,by omega,true,(unknown_iff hm hn (by omega)).mp h⟩
  rintro ⟨k,hk,r,h⟩
  have hc : k ≤ 2*m^2 := by
    obtain ⟨_,hg⟩ := h.1
    exact hg.2.1.trans (cap_upper hm)
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  refine ⟨i,by omega,?_⟩
  have hh := (unknown_iff hm hn hk).mpr h
  cases r
  · exact .inl hh
  · exact .inr hh

theorem flagged_exact (hn : 4 ≤ n) :
    flagged n = true ↔ ∃ k : ℕ, 0 < k ∧ ∃ r : Bool, answer n k r = none := by
  have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hn
  have hb := block_log (show 0 < n by omega)
  rw [flagged_iff hm hb, gap_iff hm hb]
  exact exists_congr fun k => and_congr_right fun hk => exists_congr fun _ =>
    (unknown_iff hm hb hk).symm

end Arithmetic.Machine
