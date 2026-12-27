import LocalXII.Gates

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

abbrev Bus (s : ℕ) := Option (Fin s)
abbrev Source (ι : Type) (s : ℕ) := ι ⊕ Bus s
abbrev Work (ι : Type) (s : ℕ) := Source ι s ⊕ Unit

def initial (s : ℕ) (_x : ι → B) : Bus s → B
  | none => 1
  | some _ => 0

def square (x : Source ι s → B) (_ : Unit) := x (.inr none) * x (.inr none)
def wave (x : Work ι s → B) := x (.inr ())
def external (i : ι) (x : Work ι s → B) := x (.inl (.inl i))
def power (x : Work ι s → B) := x (.inl (.inr none))
def phase (r : Fin s) (x : Work ι s → B) := x (.inl (.inr (some r)))

def addr (spos : 0 < s) (a : ℕ) : Fin s := ⟨a%s,Nat.mod_lt _ spos⟩

def recombine (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (m : ℕ)
    (x : Work ι s → B) : Bus s → B
  | none => wave x * (if m%2 = 0 then 1 else external pt x)
  | some r =>
    let k := addr spos (r.val + m/2)
    let l := addr spos (r.val + (m/2+m/2))
    (phase r x + power x * phase k x) +
      wave x * (if m%2 = 0 then 0 else external (wire l) x)

theorem initial_cost : Gates (initial (ι:=ι) (B:=B) s) 0 := by
  suffices h : ∀ i, Scalar (fun x : ι → B => initial s x i) 0 by
    simpa using (Gates.layer (f:=initial s) (u:=fun _ => 0) h)
  intro i
  cases i
  · exact .one
  · exact .zero

theorem square_cost : Gates (square (ι:=ι) (B:=B) (s:=s)) 1 :=
  single ((Scalar.read (ι:=Source ι s) (B:=B) (.inr none)).mul (Scalar.read (ι:=Source ι s) (B:=B) (.inr none)))

def degree (i : Bus s) := match i with
  | none => 1
  | some _ => 4

theorem recombine_cost (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (m : ℕ) :
    Gates (recombine (B:=B) spos pt wire m) (4*s+1) := by
  have sum : ∑ i : Bus s, degree i = 4*s+1 := by
    rw [Fintype.sum_option]
    simp [degree]
    ring
  rw [← sum]
  apply Gates.layer
  intro i
  cases i with
  | none =>
    by_cases h : m%2 = 0
    · simp only [recombine,h,if_true]
      exact (Scalar.read (ι:=Work ι s) (B:=B) (.inr ())).mul .one
    · simp only [recombine,if_neg h]
      exact (Scalar.read (ι:=Work ι s) (B:=B) (.inr ())).mul (Scalar.read (ι:=Work ι s) (B:=B) (.inl (.inl pt)))
  | some r =>
    let k := addr spos (r.val+m/2)
    let l := addr spos (r.val+(m/2+m/2))
    have v : Scalar (fun x : Work ι s → B => phase r x + power x*phase k x) 2 :=
      (Scalar.read (ι:=Work ι s) (B:=B) (.inl (.inr (some r)))).add
        ((Scalar.read (ι:=Work ι s) (B:=B) (.inl (.inr none))).mul (Scalar.read (ι:=Work ι s) (B:=B) (.inl (.inr (some k)))))
    by_cases h : m%2 = 0
    · simp only [recombine,h,if_true]
      exact v.add ((Scalar.read (ι:=Work ι s) (B:=B) (.inr ())).mul .zero)
    · simp only [recombine,if_neg h]
      exact v.add ((Scalar.read (ι:=Work ι s) (B:=B) (.inr ())).mul (Scalar.read (ι:=Work ι s) (B:=B) (.inl (.inl (wire l)))))

end Circuit

end
end LocalXII
