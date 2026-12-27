import LocalXII.PolynomialBound

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}

theorem Poly.base (h : Poly N d) : Poly N (fun i => supportBase (d i)) :=
  (fix 4).peak ((fix 2).times h)

theorem Poly.rooms {δ : ι → ℝ} (h : Poly N d) (p : Poly N fun i => ⌈(δ i)⁻¹⌉₊) :
    Poly N (fun i => Direct.room (d i) (δ i)) :=
  ((fix 8).times (h.base.raise 80)).times (p.raise 2)

theorem Poly.widths {δ : ι → ℝ} (h : Poly N d) (p : Poly N fun i => ⌈(δ i)⁻¹⌉₊)
    (pos : ∀ i, 0 < d i) (l : ∀ i, 0 < δ i) (u : ∀ i, δ i ≤ 1) :
    Poly N fun i => Direct.width (d i) (δ i) :=
  (h.rooms p).smaller fun i => by
    obtain ⟨-,-,-,-,cap⟩ := Direct.logWidth_spec (pos i) (l i) (u i)
    exact_mod_cast cap.trans (Direct.room_bounds (l i))

theorem Poly.stencilWidth (h : Poly N d) : Poly N fun i => SignReserve.W (d i) :=
  (fix 4).times ((h.plus (fix 1)).raise 2)

theorem Poly.design (h : Poly N d) : Poly N fun i => designWidth (d i) :=
  ((h.plus (fix 2)).times h.stencilWidth).plus h

theorem Poly.gcd (h : Poly N d) : Poly N fun i => gcdBits (d i) :=
  ((h.plus (fix 2)).times (h.plus (fix 1))).plus ((h.plus (fix 5)).times h)

theorem Poly.rhs (h : Poly N d) (l : Poly N w) :
    Poly N fun i => rhsBits (d i) (w i) :=
  (l.plus l).plus ((h.plus h.gcd).times l)

theorem Poly.lp (h : Poly N d) (l : Poly N w) :
    Poly N fun i => lpBits (d i) (w i) := (h.rhs l).plus (h.minor (h.rhs l))

theorem Poly.queries (h : Poly N d) (l : Poly N w) :
    Poly N fun i => lpLimit (d i) (w i) :=
  ((h.plus (fix 1)).plus ((fix 2).times h.design)).plus
    (((fix 2).times l).plus ((l.plus (fix 1)).times
      ((h.plus (fix 1)).times ((fix 2).times (l.plus l)))))

/-- Sum of dimension, augmented equation count, coefficient exponent and
    exponent for Gram determinants. Each summand is bounded by the sum. -/
def linear (m k b : ℕ) := m + (k+2*m) + b + recoveryBits m k b

theorem Poly.linear (h : Poly N a) (l : Poly N k) (p : Poly N b) :
    Poly N fun i => Resources.linear (a i) (k i) (b i) :=
  let r := l.plus ((fix 2).times h)
  ((h.plus r).plus p).plus (h.minor (r.plus (p.plus p)))

/-- Aggregate bounds for one block. The price counts calls. The other
    summands are the maximum sizes for the three families of inputs. -/
def decoder (d m : ℕ) :=
  lpLimit d m + linear (designWidth d) (SignReserve.W d) 0 +
    linear m d (rhsBits d m) + linear (m+m) m (lpBits d m)

theorem Poly.decoder (h : Poly N d) (l : Poly N w) :
    Poly N fun i => Resources.decoder (d i) (w i) :=
  (((h.queries l).plus (h.design.linear h.stencilWidth (fix 0))).plus (l.linear h (h.rhs l))).plus
    ((l.plus l).linear l (h.lp l))

theorem Poly.border (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => borderBits (D i) (n i) (b i) :=
  (fix 16).times (((p.plus (h.table l)).plus (h.table l.twice)).plus (fix 1))

theorem Poly.output (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => localBits (D i) (n i) (b i) :=
  (((fix 2).times (h.border l p)).plus ((fix 2).times (h.table l.twice))).plus (fix 2)

theorem Poly.final (h : Poly N D) (l : HasLength N n)
    (f : Poly N u) (g : Poly N v) (p : Poly N r) :
    Poly N fun i => endBits (D i) (n i) (u i) (v i) (r i) :=
  h.output l (((f.plus (fix 3)).plus (h.table l)).peak
    (((p.peak (f.plus (h.table l))).plus (fix 1)).plus (p.plus g)))

end Resources

end
end LocalXII
