import LocalXII.ImageSchedule
import LocalXII.SiteBill

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost
variable {Q : Query} {F : DetZ} {q : ℕ}

def lookup (hp : G.Monic) (n D : ℕ) (mode : Option ℤ) (x : Data) (cut : ℕ) :=
  fromWord G (prefixAt hp D n cut mode x.logs)

theorem lookup_eq (hp : G.Monic) (size : G.natDegree ≤ n) (long : 100*D^7 ≤ n)
    (sm : LeanBook D x.logs) (mode : Option ℤ) (cut : ℕ) :
    lookup hp n D mode x cut = fromWord G (readList (G.map toReal) n D cut mode x.logs) := by
  rw [lookup,prefixAt_eq hp size sm long]

def visit (Q : Query) (F : DetZ) (hp : G.Monic) (L : ℤ[X]) (d w n D : ℕ)
    (mode : Option ℤ) (x : Data) (oracle : ℕ → Vec G) (i : ℕ) :=
  let t := halfTip hp n (x.early + first D x.logs)
  let a := fun j => oracle (ask w n i mode j) + lookup hp n D mode x (ask w n i mode j)
  Backend.call Q F L G d w n i mode t (a 0) (a 1)

theorem visit_eq (cq : ExactQuery Q) (f : ExactDet F) (hp : G.Monic) (v : Valid G n D)
    (sm : LeanBook D x.logs) (L : ℤ[X]) (d w : ℕ) (mode : Option ℤ) (oracle : ℕ → Vec G) :
    visit Q F hp L d w n D mode x oracle = reply L G d w n D mode x oracle := by
  funext i
  simp only [visit,halfTip_eq,lookup_eq hp v.size v.long sm,Backend.call_eq cq f]
  rfl

def planFrom (g : ℕ → ℕ) (F : DetZ) (q : ℕ) (hp : G.Monic) (m : ℕ → ℕ) (n D : ℕ) (mode : Option ℤ)
    (T : ℤ[X]) (u : Vec G) :=
  let I := layers D (shared m g)
  entries F q (layers_monic D (shared m g)) hp mode m g n D (T %ₘ I) (toWord G u)

def plan (F : DetZ) (q : ℕ) (hp : G.Monic) := planFrom (index G) F q hp

theorem plan_eq (f : ExactDet F) (hp : G.Monic) (v : Valid G n D) (pos : 0 < q)
    {u : Vec G} (div : Scales q (toWord G u))
    (sm : LeanBook D (Direct.planner G m n D mode T u).logs) :
    plan F q hp m n D mode T u = Direct.planner G m n D mode T u := by
  unfold plan
  rw [index_eq hp]
  exact entries_eq (layers_monic _ _) hp v f pos div sm

end Reader

end
end LocalXII
