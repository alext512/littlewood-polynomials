import LocalXII.IntegerAim
import LocalXII.BoxDecode

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
open Cost
variable {d n k D s q v r u i : ℕ} {H F V : ℤ[X]} {A B : ℝ[X]} {m g : ℕ → ℕ} {mode : Option ℤ}

def nextTo (q : ℕ) (Z V : ℤ[X]) :=
  V + C (if (q:ℤ)*V.coeff 0 ≤ Z.coeff 0 then 1 else -1)

theorem nextTo_eq (p : 0 < q) (e : scaledBy q F B) :
    nextTo q F V = adjacent V B := by
  have pos : 0 < (q:ℝ) := by positivity
  have t : (q:ℤ)*V.coeff 0 ≤ F.coeff 0 ↔ (V.map toReal - B).coeff 0 ≤ 0 := by
    rw [coeff_sub,sub_nonpos,coeff_map]
    change _ ↔ (V.coeff 0:ℝ) ≤ B.coeff 0
    have mult (x y : ℝ) : (q:ℝ)*x ≤ q*y ↔ x ≤ y :=
      ⟨fun h => le_of_mul_le_mul_left h pos,fun h => mul_le_mul_of_nonneg_left h pos.le⟩
    rw [← mult _ (B.coeff 0),← e]
    exact_mod_cast Iff.rfl
  simp only [nextTo,adjacent,t]

def readTarget (s D q k : ℕ) (g : ℕ → ℕ) (F H : ℤ[X]) (mode : Option ℤ) :=
  let Z := aimTop s D g F
  let v := aimBottom s D q g
  let U := readRound v s.totient Z
  if s = 1 ∧ avoidZero k mode H U (fee g D s) then nextTo v Z U else U

theorem read_target (p : 0 < q) (hs : 0 < s) (h : scaledBy q F A)
    (mode : Option ℤ) (H : ℤ[X]) (k D : ℕ) (g : ℕ → ℕ) :
    readTarget s D q k g F H mode = target s D g A (avoid s k H mode) := by
  have hp := fee_pos hs g D
  have pos : 0 < aimBottom s D q g := by unfold aimBottom; positivity
  have e := aim_integer (g:=g) (D:=D) hs h
  simp only [readTarget,readRound_eq pos e,nextTo_eq pos e,target,avoid,forbidden]
  by_cases eq : s = 1
  · subst s
    simp only [Option.map,pick,true_and,if_true,avoid_iff k mode H _ _ hp]
  · simp [eq,pick]

theorem width_ok {δ : ℝ} (form : Full.Form s q v δ)
    (n d j : ℕ) :
    WidthTest d j n δ ↔ SignReserve.N d + 1 ≤ n ∧ 10*d^2 ≤ n ∧
      1000*d^3*(SignReserve.J d j (2*n)+10)*q + n*s ≤ n*q := by
  have eq : (1000:ℝ)*d^3*(SignReserve.J d j (2*n)+10) ≤ n*δ ↔
      1000*d^3*(SignReserve.J d j (2*n)+10)*q + n*s ≤ n*q := by
    have pq : (0:ℝ) < q := by exact_mod_cast form.pos
    have e : (n:ℝ)*δ*q = n*(q:ℝ)-n*(s:ℝ) := by
      have hh := (div_eq_iff pq.ne').mp form.frac
      rw [show (n:ℝ)*(s:ℝ) = n*((1-δ)*q) from congrArg _ hh]
      ring
    have mult (x y : ℝ) : x*q ≤ y*q ↔ x ≤ y :=
      ⟨fun h => le_of_mul_le_mul_right h pq,fun h => mul_le_mul_of_nonneg_right h pq.le⟩
    rw [← mult _ (n*δ),e,le_sub_iff_add_le]
    exact_mod_cast Iff.rfl
  exact ⟨fun h => ⟨h.size,h.low,eq.mp h.check⟩,fun h => ⟨h.1,h.2.1,eq.mpr h.2.2⟩⟩

end Direct

end
end LocalXII
