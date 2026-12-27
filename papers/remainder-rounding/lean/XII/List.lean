import Arithmetic.ExactTests
import F167.Target

/-! Exact actual-length list, including both endpoints of Part A (7)–(8). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

def level (k : ℕ) : ℝ := Real.log (2 * (k:ℝ))
def rate (d : ℕ) : ℝ := Real.log d.minFac / d.totient
def charge (n j : ℕ) : ℝ := (n:ℝ)^j / j.factorial
def indices (n k d : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun j => charge n j < Real.exp (score k d)

def b (n k d : ℕ) : ℕ := (indices n k d).sup id

def mix (n k P Q : ℕ) : ℝ :=
  b n k P * rate Q + b n k Q * rate P

structure Pair (P Q : ℕ) : Prop where
  left : IsPrimePow P
  right : IsPrimePow Q
  diff : P.minFac ≠ Q.minFac

def Mixed (n k d : ℕ) : Prop :=
  ∃ P Q, Pair P Q ∧ d = P*Q ∧ level k ≤ mix n k P Q

def pureCount (n k d : ℕ) : ℕ :=
  if level k ≤ score k d then if b n k d = 0 then 1 else b n k d + 2 else 0

/-- The order-one entry of F and all its nonidentity multiplicities. -/
def copies (n k d : ℕ) : ℕ :=
  if d = 1 then k else if IsPrimePow d then pureCount n k d
  else if Mixed n k d then 1 else 0

def raised (n k d : ℕ) : ℕ := if d = 1 then k+1 else copies n k d

def force (n k d : ℕ) : ℕ :=
  if d = 1 then k else if IsPrimePow d then b n k d else 0

def modulus (n k : ℕ) := F167.base (copies n k)
def forcedPoly (n k : ℕ) := F167.base (force n k)
def enlarged (n k : ℕ) := F167.base (raised n k)
def lengthD (n k : ℕ) := F167.firstD (raised n k)
def halfSlack (n k : ℕ) := F167.delta (raised n k) n (lengthD n k)
def slack (n k : ℕ) := 2 * halfSlack n k

structure Range (n k : ℕ) : Prop where
  pos : 0 < k
  long : (2*k)^4 ≤ n

variable {n k d j i P Q : ℕ}

theorem mem_indices : j ∈ indices n k d ↔ j ≤ k ∧ charge n j < Real.exp (score k d) := by
  simp [indices,Nat.lt_succ_iff]

theorem charge_pos (hn : 0 < n) (j : ℕ) : 0 < charge n j := by
  unfold charge
  positivity

theorem indices_integer (hn : 0 < n) (hd : IsPrimePow d) :
    j ∈ indices n k d ↔ j ≤ k ∧
      n^(j*d.totient) < d.minFac^k * j.factorial^d.totient := by
  have hφ := Nat.totient_pos.mpr hd.pos
  have hj := Nat.factorial_pos j
  rw [mem_indices,← pow_lt_pow_iff_left₀ (charge_pos hn j).le (Real.exp_pos _).le hφ.ne',
    score_power hd,charge,div_pow,← pow_mul,div_lt_iff₀ (by positivity)]
  norm_cast

theorem b_integer (hn : 0 < n) (hd : IsPrimePow d) (k : ℕ) :
    b n k d = ((range (k+1)).filter fun j =>
      n^(j*d.totient) < d.minFac^k * j.factorial^d.totient).sup id := by
  unfold b
  congr 1
  ext j
  simp only [indices_integer hn hd,mem_filter,mem_range,Nat.lt_succ_iff]

theorem pure_integer (hk : 0 < k) (hd : IsPrimePow d) :
    level k ≤ score k d ↔ (2*k)^d.totient ≤ d.minFac^k := by
  have hp := Nat.minFac_pos d
  have ht := Nat.totient_pos.mpr hd.pos
  have he : (2*k)^d.totient ≤ d.minFac^k ↔
      Real.log ((2*(k:ℝ))^d.totient) ≤ Real.log ((d.minFac:ℝ)^k) := by
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast
  rw [he,Real.log_pow,Real.log_pow,level,score,le_div_iff₀ (by positivity),mul_comm]

theorem mixed_integer (hk : 0 < k) (hp : Pair P Q) (n : ℕ) :
    level k ≤ mix n k P Q ↔ (2*k)^(P.totient*Q.totient) ≤
      Q.minFac^(b n k P*P.totient)*P.minFac^(b n k Q*Q.totient) := by
  have hp' := Nat.minFac_pos P
  have hq' := Nat.minFac_pos Q
  have ht := Nat.totient_pos.mpr hp.left.pos
  have hu := Nat.totient_pos.mpr hp.right.pos
  have he : (2*k)^(P.totient*Q.totient) ≤
      Q.minFac^(b n k P*P.totient)*P.minFac^(b n k Q*Q.totient) ↔
      Real.log ((2*(k:ℝ))^(P.totient*Q.totient)) ≤
      Real.log ((Q.minFac:ℝ)^(b n k P*P.totient) * (P.minFac:ℝ)^(b n k Q*Q.totient)) := by
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast
  rw [he,Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,level,mix,rate,Nat.cast_mul]
  have h : (0:ℝ) < P.totient * (Q.totient:ℝ) := by positivity
  rw [← mul_le_mul_iff_of_pos_left h]
  have ht' : (P.totient:ℝ) ≠ 0 := by positivity
  have hu' : (Q.totient:ℝ) ≠ 0 := by positivity
  apply iff_of_eq
  congr 1
  field_simp [ht',hu']
  ring

end
end XII
