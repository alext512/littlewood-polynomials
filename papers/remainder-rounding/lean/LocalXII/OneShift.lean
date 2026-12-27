import LocalXII.BinaryBus

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

def gather (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (e a m : ℕ)
    (x : ι → B) (p : Bool × Bus s) :=
  tower spos pt wire e (if p.1 then a else m) x p.2

def productAt (spos : 0 < s) (w : ι) (a : ℕ) (u : ι ⊕ (Bool × Bus s) → B) :=
  u (.inl w) * u (.inr (true,none)) * u (.inr (false,some (addr spos a)))

def term (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (w : ι) (e a m : ℕ)
    (x : ι → B) (_ : Unit) :=
  productAt spos w a (Sum.elim x (gather spos pt wire e a m x))

theorem term_cost (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (w : ι) (e a m : ℕ) :
    Gates (term (B:=B) spos pt wire w e a m) (2*e*(4*s+2)+2) := by
  have g : Gates (gather (B:=B) spos pt wire e a m) (2*e*(4*s+2)) := by
    rw [mul_assoc]
    simpa using constant (f:=fun r : Bool => tower (B:=B) spos pt wire e (if r then a else m))
      (fun r => tower_cost spos pt wire e _)
  have f : Scalar (productAt (B:=B) spos w a) 2 :=
    ((Scalar.read (ι:=ι ⊕ (Bool × Bus s)) (B:=B) (.inl w)).mul (Scalar.read (ι:=ι ⊕ (Bool × Bus s)) (B:=B) (.inr (true,none)))).mul
      (Scalar.read (ι:=ι ⊕ (Bool × Bus s)) (B:=B) (.inr (false,some (addr spos a))))
  exact g.keep.chain (single f)

theorem term_eq (spos : 0 < s) {pt w : ι} {wire : Fin s → ι} {x : ι → B}
    {ev : ℝ[X] →+* B} {f : ℕ → ℝ} (h : Loaded s pt wire x ev f) {c : ℝ}
    (wt : x w = ev (C (c/R))) (b e a : ℕ) :
    term spos pt wire w e a (min R (b-a)) x () = loaded ev s b e f a R c := by
  simp only [term,productAt,gather,Sum.elim_inl,Sum.elim_inr,if_true,Bool.false_eq_true,
    if_false,wt,(tower_row spos h _ _).1,(tower_row spos h _ _).2]
  rfl

end Circuit

end
end LocalXII
