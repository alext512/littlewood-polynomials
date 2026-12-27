import XII.BaseTable

/-! Executable repeated squaring and simultaneous geometric sums for the specified center. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k i j m : ℕ} {P : ℤ[X]}

def power (d : ℕ) (C : ℕ → Vec) : ℕ → ℕ → PairVec
  | 0,_ => (C 0,fun _ => 0)
  | m+1,j =>
    let u := power d C m (j/2)
    let v := join d C u u
    if j%2 = 0 then v else join d C v (C 1,C 0)

def table (d : ℕ) (f : Vec) (j : ℕ) :=
  power d (blocks d f) (Nat.clog 2 (j+1)) j

theorem power_spec (h : Range n k) (m : ℕ) (hj : j < 2^m) :
    let F := modulus n k
    power F.natDegree (blocks F.natDegree F.coeff) m j =
      encode (registers F j) := by
  dsimp only
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hj
    rw [power,show j = 0 by omega,blocks_spec h.monic (Nat.zero_le _)]
    ext a <;> simp [encode,registers,ones,coord]
  | succ m ih =>
    have hd := h.reduced 0
    have hu : j/2 < 2^m := by rwa [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
    have h1 :
        (blocks (modulus n k).natDegree (modulus n k).coeff 1,
          blocks (modulus n k).natDegree (modulus n k).coeff 0) =
          encode (registers (modulus n k) 1) := by
      rw [blocks_spec h.monic (by omega : 1 ≤ 2*(modulus n k).natDegree),
        blocks_spec h.monic (Nat.zero_le _)]
      ext a <;> simp [encode,registers,ones,coord]
    simp only [power,ih hu,h1,join_spec h]
    split <;> congr 2 <;> omega

theorem table_spec (h : Range n k) (j : ℕ) :
    table (modulus n k).natDegree (modulus n k).coeff j =
      encode (registers (modulus n k) j) :=
  power_spec h _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
    (Nat.le_pow_clog (by decide) _))

theorem table_depth (hj : j ≤ n) : Nat.clog 2 (j+1) ≤ Nat.clog 2 (n+1) :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    ((Nat.succ_le_succ hj).trans (Nat.le_pow_clog (by decide) _))

def origin (n k d : ℕ) (a : Bool) (f : Vec) : Vec :=
  let u := (table d f (independent n a)).2
  let v := (table d f n).2
  fun i => u i + (-1:ℤ)^k * (v i-u i)

theorem origin_spec (h : Guards n k) (a : Bool) :
    origin n k (modulus n k).natDegree a (modulus n k).coeff =
      (center n k a %ₘ modulus n k).coeff := by
  funext i
  rw [h.center_binary h.even a i]
  simp only [origin,table_spec h.toRange,tab,binary_power h.monic (independent_le n a),
    binary_power h.monic (le_refl n),encode]

end
end XII.Binary
