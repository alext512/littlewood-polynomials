import LocalXII.ScanT

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open scoped Classical
variable {n k i s t : ℕ}

def comparePowers (n k s j : ℕ) :=
  2^(j*lastRoot k*s.totient) < s.minFac^k ∧
  2^(j*k*s.totient) < s.minFac^(k*lastCut n k) ∧
  ∀ t ∈ remaining n k, t.minFac^(j*k*s.totient) < s.minFac^(k*t.totient)

def readB (n k s : ℕ) :=
  if s = 1 then k else
  if s ≤ radius k ∧ IsPrimePow s then high k (comparePowers n k s)
  else 0

theorem readB_eq (hn : 0 < n) (hk : 0 < k) : readB n k = b n k := by
  ext s
  unfold readB
  split
  next eq => simp [eq]
  next ne =>
    split
    next h =>
      have test (j : ℕ) : comparePowers n k s j ↔ j ≤ b n k s := by
        rw [integer_test hk h.2,comparePowers,lastRoot_eq,lastCut_eq hn,accepts]
      exact high_exact (b_size n s hk) ((test _).mpr le_rfl) fun j _ t => (test j).mp t
    next h =>
      symm
      by_contra x
      obtain ⟨p,_,l⟩ := b_act hk ne (Nat.pos_of_ne_zero x)
      exact h ⟨l,p⟩

def trials (n k s j : ℕ) :=
  if s ≤ radius k ∧ 0 < j then (remaining n k).card + 2 else 0

theorem trial_cap (n k s j : ℕ) : trials n k s j ≤ radius k + 2 := by
  unfold trials
  split
  · have le := card_filter_le (Icc 1 (radius k)) (fun s => IsPrimePow s ∧ ¬2 ∣ s ∧ ¬s ∣ n)
    rw [Nat.card_Icc] at le
    unfold remaining
    omega
  · omega

def workB (n k : ℕ) := ∑ s ∈ Icc 1 (radius k), ∑ j ∈ Icc 1 k, trials n k s j

theorem workB_le (n k : ℕ) : workB n k ≤ radius k * (k * (radius k + 2)) := by
  apply le_trans (b:=∑ _s ∈ Icc 1 (radius k), ∑ _j ∈ Icc 1 k, (radius k + 2))
  · exact sum_le_sum fun s _ => sum_le_sum fun j _ => trial_cap _ _ _ _
  · simp [Nat.card_Icc]

theorem comparison_size (hn : 0 < n) (hs : s ≤ radius k) (ht : t ≤ radius k)
    (hj : i ≤ k) :
    let a := 2+radius k
    let l := k*(2*k)*(1+radius k)
    2^(i*lastRoot k*s.totient) ≤ a^l ∧ s.minFac^k ≤ a^l ∧
    2^(i*k*s.totient) ≤ a^l ∧ s.minFac^(k*lastCut n k) ≤ a^l ∧
    t.minFac^(i*k*s.totient) ≤ a^l ∧ s.minFac^(k*t.totient) ≤ a^l := by
  have sm : s.minFac ≤ 2+radius k := by
    rcases s.eq_zero_or_pos with e|p
    · simp [e]
    · exact (Nat.minFac_le p).trans (by omega)
  have tm : t.minFac ≤ 2+radius k := by
    rcases t.eq_zero_or_pos with e|p
    · simp [e]
    · exact (Nat.minFac_le p).trans (by omega)
  have us := Nat.totient_le s
  have ut := Nat.totient_le t
  have a : k ≤ k*(2*k) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
  have b : k*(2*k) ≤ k*(2*k)*(1+radius k) := Nat.le_mul_of_pos_right _ (by omega)
  have e : i*(lastRoot k)*s.totient ≤ k*(2*k)*(1+radius k) :=
    Nat.mul_le_mul (Nat.mul_le_mul hj ((lastRoot_eq _).le.trans (rootCost_le _))) (by omega)
  have f : i*k*s.totient ≤ k*(2*k)*(1+radius k) :=
    Nat.mul_le_mul (Nat.mul_le_mul hj (by omega)) (by omega)
  have g : k*lastCut n k ≤ k*(2*k)*(1+radius k) := by
    rw [lastCut_eq hn]
    exact (Nat.mul_le_mul_left k (by omega)).trans b
  have h : k*t.totient ≤ k*(2*k)*(1+radius k) := Nat.mul_le_mul a (by omega)
  have bound (p u : ℕ) (lp : p ≤ 2+radius k) (lu : u ≤ k*(2*k)*(1+radius k)) :
      p^u ≤ (2+radius k)^(k*(2*k)*(1+radius k)) :=
    (Nat.pow_le_pow_left lp _).trans (Nat.pow_le_pow_right (by omega) lu)
  exact ⟨bound _ _ (by omega) e,bound _ _ sm (a.trans b),bound _ _ (by omega) f,
    bound _ _ sm g,bound _ _ tm f,bound _ _ sm h⟩

end Spec

end
end LocalXII
