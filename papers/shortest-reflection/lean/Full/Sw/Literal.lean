import Sw.Disproof

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Reflection
namespace Actual
variable {r n k i : ℕ} {u f : Word} {a b : Bool} {σ : ℤ}

def sig (x : Fin n → ℤ) := ∀ i, x i=1 ∨ x i= -1
def series (x : Fin n → ℤ) := ∑ i : Fin n, C (x i)*X^i.val
def reflected (x : Fin n → ℤ) (c : ℤ) := ∀ i, x (Fin.rev i) = c*x i

def hit (r : ℕ) (exactly reflect : Bool) (n : ℕ) :=
  0 < n ∧ ∃ x : Fin n → ℤ, sig x ∧ (X-1)^r ∣ series x ∧
    (exactly = true → ¬(X-1)^(r+1) ∣ series x) ∧
    (reflect = true → reflected x ((-1)^r))

def either (r n : ℕ) :=
  0 < n ∧ ∃ x : Fin n → ℤ, sig x ∧ (X-1)^r ∣ series x ∧
    ∃ c : ℤ, (c=1 ∨ c= -1) ∧ reflected x c

def letters (n : ℕ) (f : Word) (i : Fin n) := f i.val

theorem spell (s : Signs n f) : sig (letters n f) ∧ series (letters n f)=poly n f := by
  refine ⟨fun i => s _ i.isLt,?_⟩
  rw [poly,Obstruction.polynomial,←Fin.sum_univ_eq_sum_range]
  rfl

theorem signed (p : Signed n σ f) : reflected (letters n f) σ := by
  intro i
  have t : (Fin.rev i).val = turn n i.val := by simp only [Fin.rev,turn]; omega
  rw [letters,letters,t,p _ i.isLt]

theorem from_array {x : Fin n → ℤ} (s : sig x) : Signs n (toWord x) := by
  intro i hi
  rw [toWord,dif_pos hi]
  exact s _

theorem criterion : hit r a b n ↔ Possible r a b n := by
  constructor
  · rintro ⟨hn,x,s,d,e,t⟩
    have q : series x = poly n (toWord x) := (finite_poly x).symm
    rw [q] at d e
    exact ⟨hn,_,from_array s,order_iff.mpr d,fun h => (exact_iff.mpr ⟨d,e h⟩).2,
      fun h => finite_signed _ (t h)⟩
  rintro ⟨hn,f,s,d,e,t⟩
  obtain ⟨u,h⟩ := spell s
  refine ⟨hn,_,u,?_,?_,fun a => signed (t a)⟩
  · rw [h]; exact order_iff.mp d
  intro j
  rw [h]
  exact (exact_iff.mp (show Exact n r f from ⟨d,e j⟩)).2

theorem either_iff : either r n ↔ Flexible r n := by
  constructor
  · rintro ⟨hn,x,s,d,c,sg,t⟩
    refine ⟨hn,_,from_array s,order_iff.mpr (by rw [finite_poly]; exact d),?_⟩
    rcases sg with rfl|rfl
    · exact .inl (finite_signed _ t)
    exact .inr (finite_signed _ t)
  rintro ⟨hn,f,s,d,p⟩
  obtain ⟨u,h⟩ := spell s
  refine ⟨hn,_,u,by rw [h]; exact order_iff.mp d,?_⟩
  rcases p with z|z
  · exact ⟨_,.inl rfl,signed z⟩
  exact ⟨_,.inr rfl,signed z⟩

theorem exacts (r n : ℕ) (b : Bool) :
    (∀ a, Least (hit r a b) n) ↔ Requested r b n := by
  have e (a) : hit r a b = Possible r a b := funext fun _ => propext criterion
  simp only [e]
  exact ⟨fun h => ⟨h false,h true⟩,fun h a => by cases a; exact h.1; exact h.2⟩

theorem flexible (r n : ℕ) : Least (either r) n ↔ Least (Flexible r) n := by
  rw [show either r = Flexible r from funext fun _ => propext either_iff]

end Actual

end
end Shortest.Frequency
