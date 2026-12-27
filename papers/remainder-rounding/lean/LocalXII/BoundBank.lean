import LocalXII.PolynomialBound
import LocalXII.BandJoin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}

theorem Poly.matrix (h : Poly N D) : Poly N fun i => matrixBits (D i) :=
  (h.times (h.plus h)).peak (((h.plus h).plus ((h.plus (fix 0)).plus h.length)).plus
    (h.table (h.plus h).length))

theorem Poly.ticket (h : Poly N D) : Poly N fun i => Cost.ticketBits (D i) :=
  h.minor h.matrix

theorem Poly.draws (h : Poly N D) : Poly N fun i => draw (D i) :=
  (h.plus (h.table h.length)).plus (fix 1)

theorem Poly.inks (h : Poly N D) : Poly N fun i => ink (D i) :=
  ((((((h.plus h.ticket).plus h.draws).plus h.length).plus
    (h.table (h.plus h).length)).plus h.length).plus (fix 1))

theorem Poly.hissing (h : Poly N D) : Poly N fun i => hiss (D i) :=
  h.plus ((((fix 1).plus (h.times (h.plus h))).plus h).plus h)

theorem Poly.slopes (h : Poly N D) (l : HasLength N n) :
    Poly N fun i => slope (D i) (n i) :=
  (((((h.table l).plus (fix 4)).plus h.inks).plus h.draws).plus h.ticket).plus h.hissing

theorem Poly.records (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => recordBits (b i) (D i) (n i) :=
  ((p.plus (fix 10)).plus ((fix 2).times (h.table l))).plus (h.times (h.slopes l))

theorem Poly.plans (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => planBits (b i) (D i) (n i) := h.records l (p.plus (h.table l))

theorem Poly.token (h : Poly N D) (l : HasLength N n) :
    Poly N fun i => stepBits (D i) (n i) :=
  (((fix 2).times h).plus (fix 2)).times l

theorem Poly.shift (h : Poly N D) (l : HasLength N n) :
    Poly N fun i => shiftBits (D i) (n i) := h.times (h.token l)

theorem Poly.amps (h : Poly N D) (p : Poly N b) :
    Poly N fun i => ampBits (b i) (D i) :=
  (((h.plus (p.plus (fix 1))).plus (h.table h.length)).plus h).plus h

theorem Poly.bands (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => itemBits (b i) (D i) (n i) :=
  let v := h.table (h.plus h).length
  let w := h.table l
  (((((((h.plus (h.table (fix 0).length)).plus w).plus h.length).plus v).plus
    (p.plus w)).plus h.length).plus v)

theorem Poly.parts (h : Poly N D) (l : HasLength N n) (p : Poly N b) :
    Poly N fun i => prefixBits (b i) (D i) (n i) :=
  (h.bands l (h.amps p)).plus ((h.plus (fix 1)).times ((h.raise 3).plus (fix 1)))

theorem Poly.phases (h : Poly N D) (l : HasLength N n) :
    Poly N fun i => phaseBudget (D i) (D i) (n i) (D i) :=
  ((h.plus (fix 1)).times ((h.raise 3).plus (fix 1))).times
    ((((fix 2).times l).times (((fix 4).times h).plus (fix 2))).plus (fix 3))

end Resources

end
end LocalXII
