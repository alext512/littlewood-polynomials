import LocalXII.QueriesD

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

/-- Access to wires, zero and one is free. Only binary ring operations cost one. -/
inductive Scalar {B : Type} [CommRing B] {ι : Type} : ((ι → B) → B) → ℕ → Prop
  | read (i : ι) : Scalar (fun x => x i) 0
  | zero : Scalar (fun _ => 0) 0
  | one : Scalar (fun _ => 1) 0
  | add {f g : (ι → B) → B} {u v : ℕ} (p : Scalar f u) (q : Scalar g v) :
      Scalar (fun x => f x + g x) (u+v+1)
  | mul {f g : (ι → B) → B} {u v : ℕ} (p : Scalar f u) (q : Scalar g v) :
      Scalar (fun x => f x * g x) (u+v+1)

theorem Scalar.sum {f : α → (ι → B) → B} {v : ℕ}
    (h : ∀ i, Scalar (f i) v) (u : Finset α) :
    Scalar (fun x => ∑ i ∈ u, f i x) (u.card*(v+1)) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Scalar.zero (B:=B) (ι:=ι))
  | @insert i t hi ih =>
    simp only [sum_insert hi,card_insert_of_not_mem hi]
    rw [show (t.card+1)*(v+1) = v+t.card*(v+1)+1 by ring]
    exact (h i).add ih

/-- Acyclic shared registers. Layers are synchronous. Composition and finite parallel
    blocks wire only outputs of completed layers. A wire may be read repeatedly. -/
inductive Gates {B : Type} [CommRing B] :
    {ι κ : Type} → ((ι → B) → κ → B) → ℕ → Prop
  | layer {ι κ : Type} [Fintype κ] {f : (ι → B) → κ → B} {u : κ → ℕ}
      (h : ∀ i, Scalar (fun x => f x i) (u i)) : Gates f (∑ i, u i)
  | chain {ι κ τ : Type} {f : (ι → B) → κ → B} {g : (κ → B) → τ → B} {u v : ℕ}
      (h : Gates f u) (k : Gates g v) : Gates (fun x => g (f x)) (u+v)
  | keep {ι κ : Type} {f : (ι → B) → κ → B} {u : ℕ} (h : Gates f u) :
      Gates (fun x => Sum.elim x (f x)) u
  | family {ι κ α : Type} [Fintype α] {f : α → (ι → B) → κ → B} {u : α → ℕ}
      (h : ∀ i, Gates (f i) (u i)) :
      Gates (fun x (p : α × κ) => f p.1 x p.2) (∑ i, u i)

theorem single {f : (ι → B) → B} (h : Scalar f a) :
    Gates (fun x (_ : Unit) => f x) a := by
  simpa using (Gates.layer (f:=fun x (_ : Unit) => f x) (u:=fun _ => a) fun _ => h)

theorem constant [Fintype α] {f : α → (ι → B) → κ → B} (h : ∀ i, Gates (f i) a) :
    Gates (fun x (p : α × κ) => f p.1 x p.2) (Fintype.card α*a) := by
  simpa using (Gates.family (u:=fun _ => a) (f:=f) h)

end Circuit

end
end LocalXII
