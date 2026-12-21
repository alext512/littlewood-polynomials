import Sw.FaceNecessary
import Mathlib.SetTheory.Cardinal.Finite

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {i j : ℕ} {a b : Bool} {z f : Word}

abbrev ClassVector := Fin 923521 → ℤ

def actual (n : ℕ) (f : Word) : ClassVector :=
  fun i => Reflection.weight n 923521 f i

def attained (z : ClassVector) :=
  ∃ f, Signs (3*large) f ∧ Exact (3*large) 1028812403774 f ∧ actual (3*large) f = z

def pattern (x : Choice31) : ClassVector := fun i => (31:ℤ)^1151147 * variation x i

theorem recover_class {n : ℕ} {x : Choice31} (h : Writes n f (variation x)) :
    actual n f = pattern x := by
  funext j
  rw [actual,pattern,h _ j.isLt]

theorem patterns (x : Choice31) : attained (pattern x) := by
  obtain ⟨f,sg,ord,hw⟩ := (varied x).word
  exact ⟨f,sg,ord,recover_class hw⟩

theorem no_more {y : ClassVector} (p : attained y) : ∃ x, pattern x = y := by
  obtain ⟨f,sg,ord,rfl⟩ := p
  obtain ⟨z,h,t⟩ := read_top sg ord.1
  obtain ⟨x,g⟩ := common_sign h
  refine ⟨x,?_⟩
  funext i
  rw [actual,t _ i.isLt,g _ i.isLt,pattern]

theorem different : Function.Injective pattern := by
  intro x y he
  have e (j : Fin 29791) : x.1 = y.1 ∧ x.2 j = y.2 j := by
    have q := congrFun he ⟨29791*11+j.val,address_lt j.isLt (by decide : 11 < 31)⟩
    have l := mul_left_cancel₀ (pow_ne_zero 1151147 (by decide : (31:ℤ) ≠ 0)) q
    change variation x (29791*11+j.val) = variation y (29791*11+j.val) at l
    rw [variation_at,variation_at] at l
    exact face_unique l
  exact Prod.ext (e 0).1 (funext fun j => (e j).2)

def indexedPatterns : Choice31 ≃ {y // attained y} :=
  Equiv.ofBijective (fun x => ⟨pattern x,patterns x⟩)
    ⟨fun x y h => by
       apply different
       have z := congrArg (fun w : {z // attained z} => w.val) h
       dsimp only at z
       exact z,
     fun y => by
       obtain ⟨x,e⟩ := no_more y.property
       exact ⟨x,Subtype.ext e⟩⟩

theorem pattern_count : Nat.card {y // attained y} = 2^29792 := by
  rw [←Nat.card_congr indexedPatterns,Choice31,Nat.card_prod,Nat.card_fun,
      Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,Nat.card_eq_fintype_card (α:=Fin 29791), Fintype.card_fin]
  exact (pow_succ' (2:ℕ) 29791).symm

theorem retain_profile {E : Finset ℕ} {u : Word} {y : ClassVector}
    (p : attained y) (q : Requests (3*large) E u) :
    ∃ f, Signs (3*large) f ∧ Exact (3*large) 1028812403774 f ∧
        actual (3*large) f = y ∧ Follows E u f := by
  obtain ⟨x,rfl⟩ := no_more p
  obtain ⟨f,sg,ord,t,v⟩ := (varied x).select q
  exact ⟨f,sg,ord,recover_class t,v⟩

end
end Shortest.Frequency
