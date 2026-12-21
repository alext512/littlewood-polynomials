import Symmetry.Powers
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Test semantics for §§1–3.

Use genuine finite words in counts. A zero flag permits arbitrary words.
For a true flag the symmetry sign always uses the requested order.
A class is represented by any integer polynomial. Clear the power of the unit X
in the reciprocal condition to avoid truncating representatives of large degree.
-/
namespace Arithmetic
open Finset Polynomial
noncomputable section
open scoped Classical

def block (m : ℕ) : ℕ := 2 ^ m
def scale (m : ℕ) : ℝ := Real.log (block m)
def ell (m : ℕ) : ℕ := Nat.log 2 m
def cap (m : ℕ) : ℕ := ⌈(2 : ℝ) * (m : ℝ)^2 / (ell m : ℝ)⌉₊
def height (m : ℕ) : ℕ := ⌈(ell m : ℝ) ^ ((1 : ℝ) / 4)⌉₊
def eps (m : ℕ) : ℝ := 1 / (16 * (height m : ℝ))
def margin (m : ℕ) (a : ℝ) : ℝ := (2 : ℝ) ^ (⌈(m : ℝ) * (-1+a+eps m)⌉ : ℤ)
def InBlock (m n : ℕ) : Prop := block m ≤ n ∧ n < 2 * block m
def Allowed (m : ℕ) (a : ℝ) : Prop := eps m ≤ a ∧ a ≤ 7/8

def score (k d : ℕ) : ℝ := (k : ℝ) * Real.log (d.minFac : ℝ) / (d.totient : ℝ)
def cost (m j : ℕ) : ℝ := ((2 : ℝ) * block m)^j / (j.factorial : ℝ)
def orders (m k d : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun j => cost m j < Real.exp (score k d)
def mult (m k d : ℕ) : ℕ := (orders m k d).sup id

/-- A finite enumeration. The square cutoff is proved redundant for u > 0. -/
def powers (k : ℕ) (u : ℝ) : Finset ℕ :=
  (range (⌊(4 * (k : ℝ) / u)^2⌋₊+1)).filter fun d => IsPrimePow d ∧ u ≤ score k d

def retained (m k : ℕ) (a : ℝ) := powers k (a * scale m)
def extra (m k : ℕ) := powers k (eps m * scale m / 4)

def factor (m k d : ℕ) : ℤ[X] :=
  if IsPrimePow d then cyclotomic d ℤ ^ mult m k d else 1

/-- The order polynomial uses all positive multiplicities. -/
def orderPoly (m k : ℕ) : ℤ[X] :=
  (X-1)^k * ∏ᶠ d : ℕ, factor m k d

def listPoly (s : Finset ℕ) : ℤ[X] := ∏ d ∈ s, cyclotomic d ℤ

def ones (R : Type) [CommRing R] (n : ℕ) : R[X] := ∑ j ∈ range n, X^j

def wordPoly (R : Type) [CommRing R] (n : ℕ) (w : ℕ → R) : R[X] :=
  ∑ j ∈ range n, C (w j) * X^j

abbrev Bits (n : ℕ) := Fin n → Bool
def signs {n : ℕ} (f : Bits n) : Obstruction.Word :=
  fun j => if hj : j < n then if f ⟨j,hj⟩ then 1 else -1 else 0
def Mirror (n k : ℕ) (f : Obstruction.Word) : Prop :=
  ∀ j < n, f (n-1-j) = (-1 : ℤ)^k * f j
def Meets (r : Bool) (n k : ℕ) (f : Obstruction.Word) : Prop :=
  r = true → Mirror n k f
def AtLeast (n k : ℕ) (r : Bool) : Prop :=
  ∃ f : Bits n, Obstruction.Order n (signs f) k ∧ Meets r n k (signs f)
def Exact (n k : ℕ) (r : Bool) : Prop :=
  ∃ f : Bits n, Obstruction.Exact n (signs f) k ∧ Meets r n k (signs f)

abbrev modTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
abbrev toReal : ℤ →+* ℝ := Int.castRingHom ℝ
def ClassMirror (V G : ℤ[X]) (l : ℕ) : Prop :=
  V ∣ X^G.natDegree * G - X^l * G.reverse
def Parity (n : ℕ) (P V G : ℤ[X]) : Prop :=
  ∃ Q : (ZMod 2)[X], ones (ZMod 2) n = P.map modTwo * Q ∧
    V.map modTwo ∣ G.map modTwo - Q

def Admissible (n : ℕ) (r : Bool) (P V G : ℤ[X]) : Prop :=
  Parity n P V G ∧ (r = true → ClassMirror V G (n-1-P.natDegree))
def Realizes (n : ℕ) (P V G : ℤ[X]) (w : ℕ → ℝ) : Prop :=
  (P * V).map toReal ∣ wordPoly ℝ n w - (P * G).map toReal
def Feasible (n : ℕ) (r : Bool) (P V G : ℤ[X]) (c : ℝ) : Prop :=
  Admissible n r P V G ∧ ∃ w : ℕ → ℝ, (∀ j < n, |w j| ≤ c) ∧ Realizes n P V G w
def Success (m n k : ℕ) (r : Bool) (a c : ℝ) (G : ℤ[X]) : Prop :=
  0 < k ∧ k ≤ cap m ∧
    Feasible n r (orderPoly m k) (listPoly (retained m k a)) G c
def Box (m n k : ℕ) (r : Bool) (a c : ℝ) : Prop :=
  ∃ G, Success m n k r a c G
def Outer (m n k : ℕ) (r : Bool) := Box m n k r (eps m) 1
def Inner (m n k : ℕ) (r : Bool) := Box m n k r (eps m) (1-margin m (eps m))

/-- The free count already excludes all words of the prescribed reflection. -/
def Witness (n k : ℕ) (r : Bool) (P V G : ℤ[X]) (f : Bits n) : Prop :=
  Obstruction.Exact n (signs f) k ∧ (Mirror n k (signs f) ↔ r = true) ∧
    P * V ∣ Obstruction.polynomial n (signs f) - P * G
def witnesses (m n k : ℕ) (r : Bool) (a : ℝ) (G : ℤ[X]) : Finset (Bits n) :=
  univ.filter (Witness n k r (orderPoly m k) (listPoly (retained m k a)) G)

def Disagrees (m n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ r : Bool, Outer m n k r ∧ ¬ Inner m n k r
def exceptions (m : ℕ) : Finset ℕ :=
  (Ico (block m) (2 * block m)).filter (Disagrees m)
def through (Y : ℕ) : Finset ℕ :=
  (range (Y+1)).filter fun n => ∃ m : ℕ, 2 ≤ m ∧ n ∈ exceptions m
def hole (n : ℕ) : Prop :=
  ∃ h k : ℕ, 0 < k ∧ k ≤ h ∧ AtLeast n h false ∧ ¬ Exact n k false
def holesThrough (Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter hole

end
end Arithmetic
