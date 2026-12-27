import LocalXII.SizedBook
import LocalXII.ColumnsD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

open Compression

variable {l : Book} {e : Entry} {b₀ : ℕ}

theorem Small.fits (h : Small D e) (long : 100*D^7 ≤ n) : (e.diff D n).natDegree < n := by
  let j := before e.g e.s e.s
  let Q := ((e.inc D).map toReal - e.A).map rC
  have p := mem_Icc.mp h.mem
  have d0 := p.1.trans p.2
  have width := fits_wave d0 long h.index
  have high := (long_enough d0 long).1
  have half : 0 < n/2 := by omega
  change (project (signal e.s D j (stride n j) (n/2) e.g Q)).natDegree < n
  apply lt_of_le_of_lt (project_degree _) (lt_of_le_of_lt _ width)
  unfold signal
  apply natDegree_sum_le_of_forall_le
  intro z hz
  have pr := (mem_primitiveRoots p.1).mp hz
  have w := wave_control (Q:=Q) (j:=j) h.mem pr h.mass le_rfl (stride n j)
  exact (w.mul (window_control (primitive_norm p.1 pr) half)).degree

def front (P : ℝ[X]) (e : Entry) (D n b : ℕ) :=
  read e.s D n (before e.g e.s e.s) b e.g ((e.inc D).map toReal - e.A) %ₘ P

theorem front_eq (h : Small D e) (P : ℝ[X]) (n b : ℕ) :
    front P e D n b = clip b (e.diff D n) %ₘ P := by
  unfold front
  rw [← read_exact h.mem h.mass]
  rfl

def halfRead (P : ℝ[X]) (n D b : ℕ) (mode : Option ℤ) (e : Entry) :=
  bothSides P n mode (front P e D n n) (front P e D n b) (front P e D n (n-b))

theorem halfRead_eq (h : Small D e) (long : 100*D^7 ≤ n)
    (hp : W.Monic) (rc : W ∣ W.reverse) (cut : b₀ ≤ n) (mode : Option ℤ) :
    halfRead W n D b₀ mode e = clip b₀ (mix n (e.diff D n) mode) %ₘ W := by
  rw [halfRead,front_eq h,front_eq h,front_eq h,clip_end (h.fits long)]
  exact complement hp rc (h.fits long) cut mode

def readList (P : ℝ[X]) (n D b : ℕ) (mode : Option ℤ) : Book → ℝ[X]
  | [] => 0
  | e::r => readList P n D b mode r + halfRead P n D b mode e

theorem readList_eq (p : LeanBook D l) (long : 100*D^7 ≤ n)
    (hp : W.Monic) (rc : W ∣ W.reverse) (cut : b₀ ≤ n) (mode : Option ℤ) :
    readList W n D b₀ mode l = clip b₀ (rSum n D mode l) %ₘ W := by
  induction l with
  | nil => simp [readList,rSum,clip,pack]
  | cons e l ih =>
    have sm : LeanBook D l :=
      ⟨le_trans (Nat.le_succ _) p.1,fun t ht => p.2 _ (List.mem_cons_of_mem _ ht)⟩
    rw [readList,rSum,ih sm,halfRead_eq (p.2 e List.mem_cons_self) long hp rc cut,
      clip_add,add_modByMonic _ _]

end Schedule

end
end LocalXII
