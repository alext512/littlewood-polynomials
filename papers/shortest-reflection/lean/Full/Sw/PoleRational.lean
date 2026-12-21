import Sw.PoleJoint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

/-- A common rational function over the integers at every primitive root. -/
def Joint (d : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ A B : ℤ[X], ∀ z, IsPrimitiveRoot z d → aeval z B ≠ 0 ∧ f z = aeval z A / aeval z B

variable {f g : ℂ → ℂ}

theorem Joint.poly (h : ∃ A : ℤ[X], ∀ z : ℂ, f z = aeval z A) : Joint d f := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,1,fun z _ => by rw [map_one,div_one]; exact ⟨one_ne_zero,h z⟩⟩

theorem Joint.agree (h : Joint d f) (e : ∀ z, IsPrimitiveRoot z d → f z = g z) :
    Joint d g := by
  obtain ⟨A,B,a⟩ := h
  exact ⟨A,B,fun z hz => by rw [←e z hz]; exact a z hz⟩

theorem Joint.add (h : Joint d f) (k : Joint d g) : Joint d (fun z => f z+g z) := by
  obtain ⟨A,B,a⟩ := h
  obtain ⟨C,D,c⟩ := k
  refine ⟨A*D+B*C,B*D,fun z hz => ?_⟩
  obtain ⟨nb,b⟩ := a z hz
  obtain ⟨nd,t⟩ := c z hz
  rw [map_mul]
  refine ⟨mul_ne_zero nb nd,?_⟩
  dsimp only
  rw [b,t,map_add,map_mul,map_mul]
  exact div_add_div _ _ nb nd

theorem Joint.mul (h : Joint d f) (k : Joint d g) : Joint d (fun z => f z*g z) := by
  obtain ⟨A,B,a⟩ := h
  obtain ⟨C,D,c⟩ := k
  refine ⟨A*C,B*D,fun z hz => ?_⟩
  obtain ⟨nb,b⟩ := a z hz
  obtain ⟨nd,t⟩ := c z hz
  rw [map_mul]
  exact ⟨mul_ne_zero nb nd,by dsimp only; rw [b,t,map_mul,div_mul_div_comm]⟩

theorem Joint.neg (h : Joint d f) : Joint d (fun z => -f z) := by
  obtain ⟨A,B,a⟩ := h
  refine ⟨-A,B,fun z hz => ⟨(a z hz).1,?_⟩⟩
  dsimp only
  rw [(a z hz).2,map_neg,neg_div]

theorem Joint.inv (h : Joint d f) (p : ∀ z, IsPrimitiveRoot z d → f z ≠ 0) :
    Joint d (fun z => (f z)⁻¹) := by
  obtain ⟨A,B,a⟩ := h
  refine ⟨B,A,fun z hz => ⟨?_,by dsimp only; rw [(a z hz).2,inv_div]⟩⟩
  intro e
  apply p _ hz
  rw [(a z hz).2,e,zero_div]

theorem Joint.sum (f : ℕ → ℂ → ℂ) (s : Finset ℕ) (h : ∀ i ∈ s, Joint d (f i)) :
    Joint d (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => exact .poly ⟨0,fun _ => by simp⟩
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Poles

end
end Shortest.Frequency
