import Block14.Forms
import Block14.Target
import Block14.Flags

namespace Block14

/-- Site to be tested, its coefficients on the first d entries, and a
certificate in the span of the original binomial tests. -/
structure Rule where
  site : ℕ
  weights : List ℕ
  cert : List ℕ

def input (v : List ℕ) (i : ℕ) := v[i]?.getD 0

def valid (w d : ℕ) (σ : ℤ) (p : Rule) : Bool :=
  decide (p.site < 31) && every (fun i =>
    decide (pair w σ (dual (input p.cert)) i % 31 =
      pair w σ (target d p.site (input p.weights)) i % 31)) 31

def rowMask (w C d : ℕ) (p : Rule) :=
  screen C (flags w C p.site) (input p.weights) d 0

structure Frame (w C d : ℕ) : Prop where
  cap : C = 2 ∨ C = 4
  length : d ≤ w
  width : w ≤ 31

variable {w C d : ℕ} {σ : ℤ} {p : Rule} {z : Word}

theorem predicts (f : Frame w C d) (m : Modular w C z) (s : Aligned w σ z)
    (v : valid w d σ p = true) :
    dot (input p.weights) z d ≡ z p.site [ZMOD 31] := by
  obtain ⟨le,t⟩ := Bool.and_eq_true _ _ |>.mp v
  have sj := of_decide_eq_true le
  have h := linear_test f.width m s (input p.cert) (target d p.site (input p.weights))
    (fun i hi => of_decide_eq_true (every_eq t i hi))
  rw [inner,target_value _ _ (f.length.trans f.width) sj] at h
  exact Int.modEq_iff_dvd.mpr h

theorem hit (f : Frame w C d) (m : Modular w C z) (s : Aligned w σ z)
    (v : valid w d σ p = true) : (rowMask w C d p).testBit (code C z d) = true := by
  have le : p.site < 31 := of_decide_eq_true ((Bool.and_eq_true _ _).mp v).1
  apply screen_hit f.cap (starts_of_modular m f.length rfl f.cap f.width)
    (by decide : 0 < 31) _ (flag_hit f.cap (m.1 p.site le))
  rw [Int.natCast_zero,zero_add]
  exact predicts f m s v

end Block14
