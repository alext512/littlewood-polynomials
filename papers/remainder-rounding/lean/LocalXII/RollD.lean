import LocalXII.ColumnCut

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

open SignReserve

variable {B : Type} [CommRing B]
def timedAppend (s : ℕ) (f : ℕ → ℝ) (r m u : ℕ) :=
  timed s f r m + X^m * timed s f ((r+m)%s) u

theorem timed_join (s : ℕ) (f : ℕ → ℝ) (r m u : ℕ) :
    timed s f r (m+u) = timedAppend s f r m u := by
  rw [timedAppend,timed,timed,timed,pack,pack,pack,sum_range_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mod_add,Nat.add_assoc r m i,pow_add]
  ring

theorem timed_split (s : ℕ) (f : ℕ → ℝ) (r m : ℕ) :
    timed s f r m =
      (timed s f r (m/2) + X^(m/2)*timed s f ((r+m/2)%s) (m/2)) +
        X^(m/2+m/2)*(if m%2 = 0 then 0 else C (f ((r+(m/2+m/2))%s))) := by
  have eq : timed s f r m = timed s f r (m/2+m/2+m%2) := by
    congr 1
    omega
  rw [eq,timed_join, timedAppend,timed_join s f r (m/2) (m/2),timedAppend]
  by_cases even : m%2 = 0
  · simp [even,timed,pack]
  · have one : m%2 = 1 := by omega
    simp [one,timed,pack]

/-- A row of s cyclic phases and one distinguished power, over any output ring. -/
structure Strip (B : Type) where
  power : B
  cells : ℕ → B

def double (ev : ℝ[X] →+* B) (s : ℕ) (f : ℕ → ℝ) (m : ℕ) (q : Strip B) : Strip B :=
  let v := q.power * q.power
  let last := m/2+m/2
  ⟨v * (if m%2 = 0 then 1 else ev X),fun r =>
    (q.cells r + q.power*q.cells ((r+m/2)%s)) +
    v * (if m%2 = 0 then 0 else ev (C (f ((r+last)%s))))⟩

def roll (ev : ℝ[X] →+* B) (s : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → Strip B
  | 0,_ => ⟨1,fun _ => 0⟩
  | t+1,m => double ev s f m (roll ev s f t (m/2))

theorem roll_value (ev : ℝ[X] →+* B) (s : ℕ) (f : ℕ → ℝ)
    {m t : ℕ} (size : m < 2^t) :
    (roll ev s f t m).power = ev (X^m) ∧
      ∀ r : ℕ, (roll ev s f t m).cells r = ev (timed s f r m) := by
  induction t generalizing m with
  | zero =>
    have : m = 0 := by simpa using size
    simp [this,roll,timed,pack]
  | succ t ih =>
    rw [pow_succ] at size
    have low : m/2 < 2^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr size
    obtain ⟨power,cells⟩ := ih low
    rw [roll,double]
    dsimp only
    constructor
    · rw [power,← _root_.map_mul,← pow_add]
      split
      next h => rw [mul_one,show m/2+m/2=m by omega]
      next h => rw [← _root_.map_mul,← pow_succ,show m/2+m/2+1=m by omega]
    · intro r
      rw [timed_split,_root_.map_add,_root_.map_add,_root_.map_mul,_root_.map_mul,
        pow_add,_root_.map_mul,power,cells,cells]
      split <;> simp

end Compression

end
end LocalXII
