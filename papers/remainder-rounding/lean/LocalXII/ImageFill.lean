import LocalXII.ImageRational
import LocalXII.BoxBill

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost
variable {a q u c : ℕ} {Q : Query} {F : DetZ}

def rationals (Q : Query) (F : DetZ) (P T : ℤ[X]) (mode : Option ℤ) (n a b : ℕ) (i : ℕ) : ℚ :=
  if hi : i < n then ((a:ℚ)/b) *
    SignReserve.solve Q F univ (Full.matrix P mode a) (Full.rhs n P T b) (List.finRange n) ⟨i,hi⟩
  else 0

def fill (Q : Query) (F : DetZ) (P T G : ℤ[X]) (mode : Option ℤ) (n a b : ℕ) : Source G :=
  fun i j => ∑ t ∈ range (min i n), rationals Q F P T mode n a b t * SignReserve.column G t j

theorem rationals_eq (Q : Query) (F : DetZ) (P T : ℤ[X]) (mode : Option ℤ) (n a b i : ℕ) :
    (rationals Q F P T mode n a b i:ℝ) = Full.fill Q F P T mode n a b i := by
  unfold rationals Full.fill Full.expandPoint Full.get
  split <;> push_cast <;> rfl

theorem fill_eq (cq : ExactQuery Q) (f : ExactDet F) (P T G : ℤ[X]) (mode : Option ℤ)
    (n a b : ℕ) :
    real (fill Q F P T G mode n a b) = Full.oracle P T G mode n a b := by
  rw [unique_query.unique cq refQuery_exact,unique_det.unique f refDet_exact]
  funext i j
  rw [real,fill,Rat.cast_sum,Full.oracle,pref,Finset.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [Rat.cast_mul,Rat.cast_intCast,rationals_eq]
  rfl

def batch (Q : Query) (F : DetZ) (hp : G.Monic) (m : ℕ → ℕ) (L : ℤ[X])
    (d n D a b : ℕ) (mode : Option ℤ) (T : ℤ[X]) :=
  run Q F hp m L d n D a b mode T (fill Q F (layers D m) T G mode n a b)

theorem batch_eq {δ M : ℝ} {H : ℕ → ℤ}
    (cq : ExactQuery Q) (f : ExactDet F) (hp : G.Monic) (v : Valid G n D)
    (form : Full.Form a b u δ) (ledger : Full.FullLedger D n d u a b δ M mode m L G H c) :
    let T := pack n H %ₘ layers D m
    batch Q F hp m L d n D a b mode T =
      Direct.localWord m L G d n D δ mode T (Full.oracle (layers D m) T G mode n a b) := by
  intro T
  have sm := ledger.2.2.2.2.2.2.1.1.small
  have eq := fill_eq cq f (layers D m) T G mode n a b
  rw [batch,← eq]
  apply run_eq cq f hp v ledger.2.1.pos form
  rw [eq]
  exact sm

end Reader

end
end LocalXII
