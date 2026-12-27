import LocalXII.ImageZ
import LocalXII.BandJoin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost

def frontAt (hp : P.Monic) (e : Entry) (D n b : ℕ) :=
  if h : 0 < e.s then
    Cost.take hp
      (network h (slot e) D n b (pins (rep P) e.s (slot e) D n e.g (driveTerm D e)) ())
  else 0

theorem frontAt_eq (hp : P.Monic) (sm : Small D e) (long : 100*D^7 ≤ n) (b : ℕ) :
    frontAt hp e D n b = front (P.map toReal) e D n b := by
  have pos : 0 < e.s := (mem_Icc.mp sm.mem).1
  have h := costed (B:=Residue P) sm.mem sm.mass long sm.index b
  rw [frontAt,dif_pos pos]
  unfold slot
  rw [h.2.2 _ _,take_rep,front_eq sm]
  rfl

def halfAt (hp : P.Monic) (e : Entry) (D n b : ℕ) (mode : Option ℤ) :=
  let v := frontAt hp e D n
  match mode with
  | none => v b
  | some σ => (v b + C (σ:ℝ) * residueRear (hp.map toReal) n (v n - v (n-b)))%ₘ P.map toReal

theorem halfAt_eq (hp : P.Monic) (size : P.natDegree ≤ n) (sm : Small D e)
    (long : 100*D^7 ≤ n) (b : ℕ) (mode : Option ℤ) :
    halfAt hp e D n b mode = halfRead (P.map toReal) n D b mode e := by
  have le : (P.map toReal).natDegree ≤ n := natDegree_map_le.trans size
  cases mode <;> simp only [halfAt,halfRead,bothSides,frontAt_eq hp sm long,fast_tail (hp.map toReal) le]

def prefixAt (hp : P.Monic) (D n b : ℕ) (mode : Option ℤ) : Book → ℝ[X]
  | [] => 0
  | e::r => prefixAt hp D n b mode r + halfAt hp e D n b mode

theorem prefixAt_eq (hp : P.Monic) (size : P.natDegree ≤ n) (sm : LeanBook D l)
    (long : 100*D^7 ≤ n) (b : ℕ) (mode : Option ℤ) :
    prefixAt hp D n b mode l = readList (P.map toReal) n D b mode l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h : LeanBook D l := ⟨Nat.le_of_succ_le sm.1,fun t h => sm.2 t (.tail _ h)⟩
    rw [prefixAt,readList,ih h,halfAt_eq hp size (sm.2 e (.head _)) long]

end Reader

end
end LocalXII
