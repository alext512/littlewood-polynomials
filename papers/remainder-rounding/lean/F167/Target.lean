import Arithmetic.MangoldtRows

/-! Paper XII, Part A §2. Exact finite parameters and counts. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- Multiplicities are indexed by positive integers. Entry zero is ignored. -/
def Decreasing (m : ℕ → ℕ) : Prop :=
  ∀ s t : ℕ, 0 < t → s ∣ t → m t ≤ m s

def Supported (m : ℕ → ℕ) (D : ℕ) : Prop := ∀ t, D < t → m t = 0

def base (m : ℕ → ℕ) : ℤ[X] :=
  ∏ᶠ s : ℕ, if s = 0 then 1 else cyclotomic s ℤ ^ m s

def rankB (m : ℕ → ℕ) := (base m).natDegree

def capC (r j : ℕ) := r * 2^r * (j+r)^r

structure Fits (m : ℕ → ℕ) (D : ℕ) : Prop where
  two : 2 ≤ D
  rank : rankB m ≤ D
  cover : Supported m D
  strict : (1+2*(D+1)*capC (rankB m) D)^(rankB m) < 2^D

/-- Only powers of two participate in the minimum. -/
def firstD (m : ℕ → ℕ) : ℕ :=
  if h : ∃ i : ℕ, Fits m (2^i) then 2^(Nat.find h) else 0

def bits (r n : ℕ) := Nat.clog 2 (1000*n*r*capC r n)

def energy (r n : ℕ) : ℝ := 100 * r * (bits r n:ℝ)

def primeRatio (s t : ℕ) :=
  if s ∣ t ∧ IsPrimePow (t/s) then (t/s).minFac
  else if t ∣ s ∧ IsPrimePow (s/t) then (s/t).minFac
  else 1

def factor (m : ℕ → ℕ) (s t : ℕ) : ℕ :=
  (primeRatio s t)^⌈(m t : ℝ) * min 1 ((t.totient:ℝ) / s.totient)⌉₊

def priceAt (m : ℕ → ℕ) (n D s : ℕ) : ℝ :=
  (s:ℝ)^(m s+1) * (6 * max (1:ℝ) (m s) / n)^(m s) *
    ∏ t ∈ Icc 1 D, (factor m s t:ℝ)

def amplitude (m : ℕ → ℕ) (n D : ℕ) : ℝ :=
  (insert 1 ((Icc 1 D).image (priceAt m n D))).max' (insert_nonempty _ _)

def delta (m : ℕ → ℕ) (n D : ℕ) : ℝ :=
  2^32 * (D:ℝ)^13 * amplitude m n D ^ 2 * energy (rankB m) n ^ 3 / n

/-- The proof works for every D passing the numerical bounds. -/
structure Guard (m : ℕ → ℕ) (n D : ℕ) : Prop extends Fits m D where
  mono : Decreasing m
  positive : 1 ≤ rankB m
  long : 18*D^7 ≤ n
  margin : delta m n D ≤ 1

def agrees (P : ℤ[X]) (n : ℕ) (a : ℕ → ℤ) (w : ℕ → ℝ) : Prop :=
  P.map toReal ∣ wordPoly ℝ n w - (wordPoly ℤ n a).map toReal

def represents (P : ℤ[X]) (n : ℕ) (a : ℕ → ℤ) (f : Bits n) : Prop :=
  P ∣ wordPoly ℤ n (signs f) - wordPoly ℤ n a

def reflects {R : Type} [CommRing R] (n : ℕ) (σ : R) (u : ℕ → R) : Prop :=
  ∀ j < n, u (n-1-j) = σ * u j

def allWords (P : ℤ[X]) (n : ℕ) (a : ℕ → ℤ) : Finset (Bits n) :=
  univ.filter (represents P n a)

def neither (P : ℤ[X]) (n : ℕ) (a : ℕ → ℤ) : Finset (Bits n) :=
  (allWords P n a).filter fun f =>
    ¬ reflects n 1 (signs f) ∧ ¬ reflects n (-1) (signs f)

def fixed (P : ℤ[X]) (n : ℕ) (a : ℕ → ℤ) (σ : ℤ) : Finset (Bits n) :=
  (allWords P n a).filter fun f => reflects n σ (signs f)

end
end F167
