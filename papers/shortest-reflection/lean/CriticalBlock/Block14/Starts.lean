import Block14.Model

namespace Block14

/-- A start is represented by d base-b digits, the low digit first. -/
def digit (b : ℕ) (x : ℤ) := ((x+b-1)/2).toNat

def code (b : ℕ) (z : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => code b z n + digit b (z n) * b^n

def Starts (b d : ℕ) (z : Word) :=
  ∀ i < d, digit b (z i) < b ∧ z i = 1-(b:ℤ)+2*digit b (z i)

variable {b n w C : ℕ} {x y : Word}

theorem starts_of_modular (a : Modular w C x) (h : n ≤ w)
    (e : C = b) (hb : b = 2 ∨ b = 4) (hw : w ≤ 31) : Starts b n x := by
  intro i hi
  obtain ⟨le,odd⟩ := a.1 i (by omega)
  rw [if_pos (show i < w by omega)] at odd
  rw [abs_le] at le
  unfold digit
  omega

theorem shrink (s : Starts b (n+1) x) : Starts b n x :=
  fun i hi => s i (by omega)

theorem code_lt (s : Starts b n x) : code b x n < b ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have prev := ih (shrink s)
    have h := Nat.mul_le_mul_right (b^n) (s n (by omega)).1
    rw [Nat.succ_mul] at h
    rw [code,pow_succ',Nat.add_comm]
    omega

theorem same_start (a : Starts b n x) (c : Starts b n y)
    (eq : code b x n = code b y n) : ∀ i < n, x i = y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lt := code_lt (shrink a)
    have rt := code_lt (shrink c)
    rw [code,code] at eq
    have same : digit b (x n) = digit b (y n) := by
      rcases lt_trichotomy (digit b (x n)) (digit b (y n)) with l | h | g
      · have aux := Nat.mul_le_mul_right (b^n) l
        rw [Nat.succ_mul] at aux
        omega
      · exact h
      · have aux := Nat.mul_le_mul_right (b^n) g
        rw [Nat.succ_mul] at aux
        omega
    rw [same] at eq
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact (a i (by omega)).2.trans (by rw [same]; exact (c i (by omega)).2.symm)
    · exact ih (shrink a) (shrink c) (Nat.add_right_cancel eq) i e

end Block14
