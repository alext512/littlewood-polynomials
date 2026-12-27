import LocalXII.RemainderQ
import LocalXII.QueriesD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

def boxDiv (s D : ℕ) (g : ℕ → ℕ) := ∏ t ∈ Icc 1 D, (s*t)^g t
def token (D n : ℕ) (e : Entry) :=
  let j := before e.g e.s e.s
  2 * stride n j ^ j * (boxDiv e.s D e.g * (n/2))
def totalDiv (D n : ℕ) : Book → ℕ
  | [] => 1
  | e::l => totalDiv D n l * token D n e

theorem bar_scale (p : 0 < n) : Scales n (bar n) := by
  intro i
  change Whole n ((pack n (fun _ => 1/(n:ℝ))).coeff i)
  rw [Compression.site]
  split
  · exact ⟨1,by rw [Int.cast_one,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]⟩
  · apply whole_zero

theorem core_scale (hs : 0 < s) (D : ℕ) (g : ℕ → ℕ) :
    Scales (boxDiv s D g) (core s D g) :=
  scales_prod (Icc 1 D) (fun t => (s*t)^g t) _ fun _ ht =>
    (bar_scale (Nat.mul_pos hs (mem_Icc.mp ht).1)).pow _

theorem kernel_scale (hs : 0 < s) (p : 0 < n) (D j Z : ℕ) (g : ℕ → ℕ) :
    Scales (boxDiv s D g * n) (kernel s D j Z n g) := by
  have int : Scales 1 ((X^Z-1)^j) := by
    have h := mapped 1 ((X^Z-1)^j)
    rwa [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one] at h
  simpa only [one_mul] using (int.mul (core_scale hs D g)).mul (bar_scale p)

theorem diff_scale (e : Entry) (p : 0 < e.s) (hn : 2 ≤ n) (a : Scales (2*q) e.A) :
    Scales (q*token D n e) (e.diff D n) := by
  let j := before e.g e.s e.s
  let Z := stride n j
  have h : 0 < Z := stride_pos (by omega) _
  have x := (mapped (2*q) (e.inc D)).sub a
  intro i
  rw [Entry.diff,changeR,exact_rows p]
  have k := kernel_scale p (show 0 < n/2 by omega) D j Z e.g i
  have r := (x.amp (s:=e.s) j Z h (i%e.s)).mul k
  rw [show 2*q*Z^j*(boxDiv e.s D e.g * (n/2)) = q*token D n e from by
    dsimp [token,j,Z]; ring] at r
  exact r

end Cost

end
end LocalXII
