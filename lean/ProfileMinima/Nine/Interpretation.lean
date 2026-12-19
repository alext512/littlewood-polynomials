import Nine.Polynomial
import Nine.Rotate
import Nine.Maxima

namespace Nine
open Finset

/-! Literal formulation of (4), before centering. The length n is even.
Every residue is represented by some positive even length. -/

def Original (k n : ℕ) (reflect : Bool) (x : Vec) : Prop :=
  Condition k x ∧ (∀ i, x i % 2 = (size n i : ℤ)%2) ∧
  (reflect = true → ∀ i, x (res n - 1 - i) = (-1:ℤ)^k * x i)

def objectives (k n : ℕ) (reflect : Bool) (f : Vec → ℤ) : Set ℤ :=
  {a | ∃ x, Original k n reflect x ∧ f x = a}

def localMinima (k : ℕ) (reflect : Bool) (f : Vec → ℤ) : Set ℤ :=
  {a | ∃ n : ℕ, 0 < n ∧ n%2 = 0 ∧ IsLeast (objectives k n reflect f) a}

def Invariant (f : Vec → ℤ) := ∀ a x, f (rotate a x) = f x

variable {g n : ℕ} {r : Remainder} {f : Vec → ℤ}

theorem centered_parity (hn : n%2 = 0) (x : Vec) :
    (∀ i, x i % 2 = (size n i : ℤ)%2) ↔
      Parities (res n) (rotate (center (res n)) x) := by
  rw [forall_shift (center (res n))]
  simp only [literal n hn,Parities,rotate]

theorem centered_mirror (g n : ℕ) (r : Remainder) (x : Vec) :
    (∀ i, x (res n - 1 - i) = (-1:ℤ)^(order g r) * x i) ↔
      Mirror r (rotate (center (res n)) x) := by
  rw [forall_shift (center (res n))]
  simp only [shift_reflect,sgn_order,Mirror,rotate]

theorem original_iff (g : ℕ) (r : Remainder) (hn : n%2 = 0) (reflect : Bool) (x : Vec) :
    Original (order g r) n reflect x ↔
      Usable g r (res n) reflect (rotate (center (res n)) x) := by
  rw [Original,condition_iff,← rotate_iff (center (res n)),centered_parity hn,centered_mirror]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.power,h.1.parity,h.2⟩⟩

theorem cost_equiv (g : ℕ) (r : Remainder) (hn : n%2 = 0) (reflect : Bool) (i : Invariant f) :
    objectives (order g r) n reflect f = costs g r (res n) reflect f := by
  ext a
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,(original_iff g r hn reflect x).mp h,i _ _⟩
  · rintro ⟨x,h,rfl⟩
    refine ⟨rotate (-center (res n)) x,?_,i _ _⟩
    rwa [original_iff _ _ hn,rotate_return]

theorem represents (d : Fin 9) : ∃ n : ℕ, 0 < n ∧ n%2 = 0 ∧ res n = d := by
  refine ⟨2*(5*d.val+9),by omega,by omega,?_⟩
  fin_cases d <;> decide

theorem maxima_equiv (g : ℕ) (r : Remainder) (reflect : Bool) (i : Invariant f) :
    localMinima (order g r) reflect f = minimaSet g r reflect f := by
  ext a
  constructor
  · rintro ⟨n,_,e,h⟩
    rw [cost_equiv g r e reflect i] at h
    exact ⟨_,h⟩
  · rintro ⟨d,h⟩
    obtain ⟨n,p,e,t⟩ := represents d
    exact ⟨n,p,e,by rwa [cost_equiv g r e reflect i,t]⟩

theorem all_costs (g : ℕ) (r : Remainder) (hn : n%2 = 0) (reflect : Bool) :
    (∃ a, IsLeast (objectives (order g r) n reflect first) a) ∧
    (∃ a, IsLeast (objectives (order g r) n reflect mass) a) := by
  rw [cost_equiv g r hn reflect (f := first) rotate_first,
    cost_equiv g r hn reflect (f := mass) rotate_mass]
  exact both_exist g r _ _

end Nine
