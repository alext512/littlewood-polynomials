import LocalXII.ImageLift
import LocalXII.ImageR
import LocalXII.ImageTicket

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

structure Valid (G : ℤ[X]) (n D : ℕ) : Prop where
  positive : 0 < n
  two : 2 ≤ n
  long : 100*D^7 ≤ n
  size : G.natDegree ≤ n
  reverse : G.map toReal ∣ (G.map toReal).reverse

theorem finite_sum (v : Valid G n D) (sm : LeanBook D l) (mode : Option ℤ) :
    (rSum n D mode l).natDegree < n := by
  induction l with
  | nil => simpa [rSum] using v.positive
  | cons e l ih =>
    have h : LeanBook D l := ⟨Nat.le_of_succ_le sm.1,fun t h => sm.2 t (.tail _ h)⟩
    rw [rSum]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (ih h)
      (mix_deg ((sm.2 e (.head _)).fits v.long) mode))

def previousZ (hp : G.Monic) (T : ℤ[X]) (n D : ℕ) (mode : Option ℤ) (l : Book) :=
  T + AdjoinRoot.modByMonicHom hp (blend G (first D l) n mode)

theorem previousZ_eq (hp : G.Monic) (T : ℤ[X]) (n D : ℕ) (mode : Option ℤ) (l : Book) :
    previousZ hp T n D mode l = storedZ G T n D mode l := by
  rw [previousZ,blend_eq,first_mix,AdjoinRoot.modByMonicHom_mk]
  rfl

open Cost
variable {F : DetZ} {q : ℕ}

def calculate (F : DetZ) (q : ℕ) (hp : G.Monic) (T : ℤ[X]) (E : ℝ[X]) (D n : ℕ) (mode : Option ℤ)
    (m : ℕ → ℕ) : ℕ → (ℕ → ℕ) → Book
  | 0, _ => []
  | r+1, g =>
    if ∃ t ∈ Icc 1 D, m t < g t then
      let s := Direct.select D m g
      let l := calculate F q hp T E D n mode m r (before g s)
      emit F (2*(q*totalDiv D n l)) D s mode m g (previousZ hp T n D mode l) (E + prefixAt hp D n n mode l) :: l
    else []

theorem calculate_eq (hp : G.Monic) (v : Valid G n D) (f : ExactDet F)
    (pos : 0 < q) (div : Scales q E) (enough : (layers D g).natDegree ≤ r)
    (h : LeanBook D (Direct.expand G T E D n mode m r g)) :
    calculate F q hp T E D n mode m r g = Direct.expand G T E D n mode m r g := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [Direct.expand] at h
    rw [calculate,Direct.expand]
    split <;> rename_i test
    · rw [if_pos test] at h
      have sub : LeanBook D (Direct.expand G T E D n mode m r (before g (Direct.select D m g))) :=
        ⟨Nat.le_of_succ_le h.1,fun t ht => h.2 t (.tail _ ht)⟩
      have chosen := Direct.select_spec test
      have drop := chosen.shrink
      have good : (layers D (before g (Direct.select D m g))).natDegree ≤ r := by omega
      have prior := Direct.expand_valid (P:=G) (n:=n) T E mode m good
      have whole := stored_gap hp v.two div prior
      have paid := Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos pos (book_divisor sub v.long).1)
      simp only [ih good sub,previousZ_eq,prefixAt_eq hp v.size sub v.long,
        ← actual_stored sub v.long hp v.reverse (finite_sum v sub mode),
        emit_eq f paid (mem_Icc.mp chosen.mem).1 whole]
    · rfl

def entries (F : DetZ) (q : ℕ) (hp : P.Monic) (hg : G.Monic) (mode : Option ℤ) (m g : ℕ → ℕ)
    (n D : ℕ) (T : ℤ[X]) (E : ℝ[X]) : Data :=
  let Z := liftAt hp T n mode
  ⟨Z,calculate F q hg (top hg Z n mode) E D n mode m (layers D g).natDegree g⟩

theorem entries_eq (hp : P.Monic) (hg : G.Monic) (v : Valid G n D)
    (f : ExactDet F) (pos : 0 < q) (div : Scales q E)
    (h : LeanBook D (Direct.issue P G mode m g n D T E).logs) :
    entries F q hp hg mode m g n D T E = Direct.issue P G mode m g n D T E := by
  simp only [Direct.issue] at h
  simp only [entries,liftAt_eq,top_eq,calculate_eq hg v f pos div le_rfl h,Direct.issue]

end Reader

end
end LocalXII
