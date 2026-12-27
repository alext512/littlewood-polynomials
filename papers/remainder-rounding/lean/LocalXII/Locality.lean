import LocalXII.Blocks

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

def extent (n : ℕ) : Option ℤ → ℕ
  | none => n
  | some _ => n/2

def location (n i : ℕ) : Option ℤ → ℕ
  | none => i
  | some _ => if i < n/2 then i else n/2+n/2-1-i

def polarity (n i : ℕ) : Option ℤ → ℤ
  | none => 1
  | some σ => if i < n/2 then 1 else σ

def ask (w n i : ℕ) (mode : Option ℤ) (e : ℕ) :=
  cut w (extent n mode) (which w (extent n mode) (location n i mode) + e)

def boundary (G : ℤ[X]) (mode : Option ℤ) (l : ℕ) (t : Vec G) (a : ℕ) (x : Vec G) :=
  if a = 0 then 0 else
    if a = l then
      match mode with
      | none => x
      | some σ => middle G l σ t x
    else ordinaryCut G a x

def overrideSet (n : ℕ) : Option ℤ → Finset ℕ
  | none => ends n
  | some _ => ∅

def overrideBit (n : ℕ) : Option ℤ → ℕ → ℤ
  | none => endBit n
  | some _ => fun _ => 1

/-- Two vector inputs and exactly one local copy of the Part C routine.
No oracle, previous output word or full target array is an argument. -/
def answer (L G : ℤ[X]) (d w n i : ℕ) (mode : Option ℤ) (t x y : Vec G) : ℤ :=
  let a := ask w n i mode 0
  let b := ask w n i mode 1
  let T := boundary G mode (extent n mode) t
  polarity n i mode * piece L G d a (b-a) (overrideSet n mode) (overrideBit n mode)
    (T a x) (T b y) (location n i mode-a)

theorem ask_bounds {w n i : ℕ} (width : 0 < w) (long : 4*w ≤ n)
    (valid : i < n) {mode : Option ℤ} (even : ∀ σ, mode = some σ → Even n) :
    let a := ask w n i mode 0
    let b := ask w n i mode 1
    a ≤ location n i mode ∧ location n i mode < b ∧ b ≤ extent n mode ∧
      extent n mode ≤ n ∧ w ≤ b-a ∧ b-a ≤ 2*w := by
  have fit : w ≤ extent n mode := by cases mode <;> simp only [extent] <;> omega
  have lt : location n i mode < extent n mode := by
    cases mode with
    | none => exact valid
    | some σ =>
      obtain ⟨l,h⟩ := even σ rfl
      rw [location,extent]
      split <;> omega
  obtain ⟨ok,lo,hi⟩ := which_ok width fit lt
  have h := (cut_step width ok).2
  exact ⟨lo,hi,cut_le _ _ _,by cases mode <;> simp [extent,Nat.div_le_self],h⟩

theorem boundary_end (G : ℤ[X]) (l : ℕ) (t : Vec G) (P : ℕ → Vec G) (a : ℕ) :
    boundary G none l t a (P a) = cutData G l P (P l) a := by
  by_cases e : a=l
  · simp [e,boundary,cutData]
  simp [boundary,cutData,e]

theorem boundary_mid (G : ℤ[X]) (σ : ℤ) (l : ℕ) (t : Vec G) (P : ℕ → Vec G) (a : ℕ) :
    boundary G (some σ) l t a (P a) = cutData G l P (middle G l σ t (P l)) a := by
  by_cases e : a=l
  · simp [e,boundary,cutData]
  simp [boundary,cutData,e]

theorem two_queries (L G : ℤ[X]) (d w n i : ℕ) (mode : Option ℤ) (t : Vec G) (P : ℕ → Vec G) :
    answer L G d w n i mode t (P (ask w n i mode 0)) (P (ask w n i mode 1)) =
      blocks L G d w n t P mode i := by
  cases mode with
  | none =>
    simp only [answer,boundary_end,polarity,one_mul,overrideSet,overrideBit,extent,location,
      ask,blocks,free,readSpan,stitch,unitBlock,len,Nat.add_zero]
  | some σ =>
    by_cases h : i < n/2 <;>
      simp only [answer,boundary_mid,polarity,one_mul,overrideSet,overrideBit,extent,location,
        ask,blocks,folded,doubled,leftEnd,readSpan,stitch,unitBlock,len,Nat.add_zero,h,↓reduceIte]

end
end LocalXII
