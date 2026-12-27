import SignReserve.Coordinates
import SignReserve.Tracks

namespace SignReserve
open Finset Polynomial
variable {r n q d j : ℕ}

def frame (V : ℕ → ZV r) (q n j u : ℕ) :=
  sample V (path r q n j u)

/-- Fractional coordinate before rounding. Only integer determinants and rational
arithmetic are used and there is no propagation of earlier rounding errors. -/
def scaled (D : DetFn r) (V : ℕ → ZV r) (q n j u : ℕ) (c : ℚ) (y : ZV r) (i : Fin r) :=
  c * coords D (frame V q n j u) y i

def send (D : DetFn r) (V : ℕ → ZV r) (q n j : ℕ) (c : ℚ) (y z : ZV r) (u : ℕ) :=
  whole V q n j u (if u = 0 then z else fun i => ⌊scaled D V q n j u c y i⌋)

def anchorCoords (D : DetFn r) (V : ℕ → ZV r) (A : Fin r → Fin n) (v : ZV r) :=
  coords D (sample V fun i => A i) v

def ship (D : DetFn r) (V : ℕ → ZV r) (q : ℕ) (A : Fin r → Fin n) (v : ZV r) :
    Option (Fin r) → ℕ → ZV r
  | none => send D V q n 0 (-1) v (-v)
  | some i => send D V q n (A i) (anchorCoords D V A v i) (V (A i)) 0

noncomputable section

variable {L G : ℤ[X]} {D' : DetFn G.natDegree}

theorem scaled_sum (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D') (j u : ℕ) (c : ℚ) (y : ZV G.natDegree) :
    ∑ i, (scaled D' (column G) q n j u c y i:ℝ) • realCol (column G) (path _ q n j u i) =
      (c:ℝ) • toR y := by
  have lin : LinearIndependent ℝ (fun i => toR (frame (column G) q n j u i)) :=
    block_independent g h s.prime s.large u (start _ q n u j)
  simp only [scaled,Rat.cast_mul,mul_smul,← Finset.smul_sum]
  exact congrArg ((c:ℝ) • ·) (cd.expansion lin y)

theorem sent_track (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D') (j : ℕ) (c : ℚ)
    (y z : ZV G.natDegree) (e : RV G.natDegree)
    (small : ∀ i, |e i| ≤ 2*(d:ℝ))
    (startEq : toR (whole (column G) q n j 0 z) + drift (column G) q n j 0 e =
      (c:ℝ) • toR y) :
    ∃ t : Track (column G) q n d j, t.aim = (c:ℝ) • toR y ∧
      ∀ u, packet t u = send D' (column G) q n j c y z u := by
  let f u i := scaled D' (column G) q n j u c y i
  refine ⟨⟨(c:ℝ) • toR y,fun u => if u = 0 then z else fun i => ⌊f u i⌋,
    fun u => if u = 0 then e else fun i => (f u i:ℝ) - (⌊f u i⌋:ℝ),?_,?_⟩,rfl,fun _ => rfl⟩
  · intro u i
    by_cases zero : u = 0
    · simpa only [if_pos zero] using small i
    simp only [if_neg zero,← Rat.floor_cast (α:=ℝ)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    have a : (1:ℝ) ≤ d := by exact_mod_cast h.pos
    linarith [Int.lt_floor_add_one (f u i:ℝ)]
  · intro u
    by_cases zero : u = 0
    · subst u; simpa using startEq
    simp only [if_neg zero,whole,drift,realCol,toR_sum,toR_smul,sub_smul,sum_sub_distrib]
    rw [add_comm, sub_add_cancel]
    exact scaled_sum g h s cd j u c y

end
end SignReserve
