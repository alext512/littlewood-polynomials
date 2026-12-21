import Transport.Odd

/-! Disjoint finite sites. The moving permutation and the position in its
destination orbit are different fields, with no equality assumed. -/
namespace Transport

variable {d : ℕ} {B G : Type*}

abbrev Copy (A : B → ℤ) := Σ b : B, Fin (count (A b))

abbrev Address (A : B → ℤ) (d : ℕ) := Copy A × Moving d

abbrev Good (G : Type*) (d : ℕ) := G × Rearr d

abbrev Site (B G : Type*) (d : ℕ) := B ⊕ Good G d

structure Layout (B G : Type*) (d : ℕ) where
  A : B → ℤ
  source : B → ℤ
  values : G → Fin d → ℤ
  orbit : G → Rearr d → ℤ
  motion : Copy A → Rearr d → ℤ
  target : Address A d → Good G d

def point (D : Layout B G d) (u : Good G d) : ℤ :=
  D.orbit u.1 u.2

def label (D : Layout B G d) (a : Address D.A d) : G :=
  (D.target a).1

def position (D : Layout B G d) : Site B G d → ℤ :=
  Sum.elim D.source (point D)

/-- The finite hypotheses on the partition and the supplied moving families.
All nonidentity arrows are included in the domain of target. -/
structure Fits (D : Layout B G d) : Prop where
  odd : ∀ b, Odd (D.A b)
  free : ∀ g, IsReading (D.values g) (D.orbit g)
  affine : ∀ c, IsReading indices (D.motion c)
  origin : ∀ c, D.motion c 1 = D.source c.1
  lands : ∀ a, point D (D.target a) = D.motion a.1 a.2.val
  separate : Function.Injective (label D)

theorem disjoint_hits {D : Layout B G d} (hd : Fits D) : Function.Injective D.target :=
  fun _ _ he => hd.separate (congrArg Prod.fst he)

def initial (w : G → ℤ) (u : Good G d) : ℤ :=
  w u.1 * parity u.2

def desired (D : Layout B G d) (a : Address D.A d) : ℤ :=
  (D.A a.1.1).sign * parity a.2.val

def Oriented (D : Layout B G d) (w : G → ℤ) : Prop :=
  (∀ g, Sign (w g)) ∧ ∀ a, initial w (D.target a) = desired D a

noncomputable def after (D : Layout B G d) (w : G → ℤ) (u : Good G d) : ℤ := by
  classical
  exact if u ∈ Set.range D.target then -initial w u else initial w u

noncomputable def signs (D : Layout B G d) (w : G → ℤ) : Site B G d → ℤ :=
  Sum.elim (fun b => (D.A b).sign) (after D w)

theorem at_hit (D : Layout B G d) (w : G → ℤ) (a : Address D.A d) :
    after D w (D.target a) = -initial w (D.target a) := by
  classical
  unfold after
  exact if_pos (Set.mem_range_self a)

theorem untouched (D : Layout B G d) (w : G → ℤ) (u : Good G d)
    (hu : u ∉ Set.range D.target) : after D w u = initial w u := by
  classical
  unfold after
  exact if_neg hu

theorem signs_unit {D : Layout B G d} (hd : Fits D) {w : G → ℤ} (hw : Oriented D w)
    (u : Site B G d) : Sign (signs D w u) := by
  classical
  cases u with
  | inl b => exact odd_sign (hd.odd b)
  | inr v =>
    have hv : Sign (initial w v) := sign_mul (hw.1 v.1) (parity_unit v.2)
    change Sign (after D w v)
    unfold after
    split
    · exact sign_neg hv
    · exact hv

end Transport
