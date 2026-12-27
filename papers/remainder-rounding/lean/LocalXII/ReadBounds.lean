import LocalXII.ReadMeter
import LocalXII.BoundBlock
import LocalXII.BillE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}

theorem Poly.read (h : Poly N D) (l : HasLength N n) :
    Poly N (fun i => boundRead (D i) (n i)) :=
  ((fix 3).times (h.phases l)).plus (h.times (Poly.times l (fix 6)))

theorem Poly.search (h : Poly N D) :
    Poly N (fun i => binary (D i)) :=
  let v := (fix 2).times h
  h.times (((h.plus (v.times (h.plus (fix 1)))).plus v).plus (fix 1))

theorem Poly.page (h : Poly N D) (l : HasLength N n) (p : Poly N w) :
    Poly N (fun i => Resources.page (D i) (n i) (w i)) :=
  let r := h.times (h.read l)
  (h.search.plus (h.times (r.plus (h.plus (fix 1))))).plus (p.times r)

/-- All entries are dense through D. A common positive denominator for the
    real entries and separate signed integer coefficients are counted here. -/
def storage (D n u v : ℕ) :=
  v+1+(D+1)*(u+2) + D*((D+1)*(D+1) + D+1 +
    (D+1)*(u+v+2) + 2*(D+1)*(u+2)) +
    (prefixBits u D n + v + stepBits D n + 2)

theorem Poly.storage (h : Poly N D) (l : HasLength N n) (f : Poly N u) (g : Poly N v) :
    Poly N fun i => Resources.storage (D i) (n i) (u i) (v i) :=
  let r := h.plus (fix 1)
  let t := f.plus (fix 2)
  let c := ((r.times r).plus h).plus (fix 1)
  let p := (c.plus (r.times ((f.plus g).plus (fix 2)))).plus (((fix 2).times r).times t)
  (((g.plus (fix 1)).plus (r.times t)).plus (h.times p)).plus
    ((((h.parts l f).plus g).plus (h.token l)).plus (fix 2))

def perSite (D n d a l : ℕ) :=
  let u := planBits a D n
  let v := a + shiftBits D n
  page D n 2 + storage D n u v + endBits D n u v a + decoder d l

theorem Poly.perSite (h : Poly N D) (l : HasLength N n) (p : Poly N a) (g : Poly N d)
    (s : Poly N w) :
    Poly N fun i => Resources.perSite (D i) (n i) (d i) (a i) (w i) :=
  let f := h.plans l p
  let b := p.plus (h.shift l)
  (((h.page l (fix 2)).plus (h.storage l f b)).plus
    (h.final l f b p)).plus (g.decoder s)

theorem Poly.bigD (hk : Poly N k) : Poly N fun i => D₀ (k i) :=
  (fix 4).times ((((fix 2).times hk).raise 6).raise 3)

theorem Poly.initial (hk : Poly N k) (l : HasLength N n) :
    Poly N fun i => initialBits (n i) (k i) := hk.bigD.records l (fix 0)

theorem Poly.interim (h : Poly N D) (l : HasLength N n) (hk : Poly N k) :
    Poly N fun i => Cost.interim (D i) (n i) (k i) :=
  ((hk.initial l).plus (fix 3)).plus (h.table l)

theorem Poly.later (h : Poly N D) (l : HasLength N n) (hk : Poly N k) :
    Poly N fun i => laterBits (D i) (n i) (k i) :=
  h.records l ((h.interim l hk).plus (h.table l))

theorem Poly.last (h : Poly N D) (l : HasLength N n) (hk : Poly N k) :
    Poly N fun i => lastBits (n i) (k i) (D i) :=
  (((h.interim l hk).peak ((h.later l hk).plus (h.table l))).plus (fix 1)).plus
    ((hk.bigD.shift l).plus (h.shift l))

end Resources

end
end LocalXII
