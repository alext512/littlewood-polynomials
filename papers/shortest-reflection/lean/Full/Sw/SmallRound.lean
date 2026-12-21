import Sw.SmallMirror

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
def Near (a b : ℤ) := -18 ≤ 2*a-b ∧ 2*a-b ≤ 18 ∧ -18 ≤ 2*b-a ∧
  2*b-a ≤ 18 ∧ -18 ≤ a+b ∧ a+b ≤ 18

instance (a b : ℤ) : Decidable (Near a b) := by unfold Near; infer_instance

theorem square : ∀ i j : Fin 18,
    let a : ℤ := i.val
    let b : ℤ := j.val
    Near a b ∨ Near (a-18) b ∨ Near a (b-18) ∨ Near (a-18) (b-18) := by
  decide +kernel

theorem reduce_pair (a b : ℤ) : ∃ x y : ℤ, Near (a+18*x) (b+18*y) := by
  have t := square ⟨(a%18).toNat,by omega⟩ ⟨(b%18).toNat, by omega⟩
  dsimp only at t
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at t
  rcases t with h|h|h|h
  · exact ⟨-(a/18),-(b/18),by unfold Near at *; omega⟩
  · exact ⟨-(a/18)-1,-(b/18),by unfold Near at *; omega⟩
  · exact ⟨-(a/18),-(b/18)-1,by unfold Near at *; omega⟩
  · exact ⟨-(a/18)-1,-(b/18)-1,by unfold Near at *; omega⟩

theorem Near.mate {a b : ℤ} (h : Near a b) : Near a (a-b) := by unfold Near at *; omega

def forward (x : Word) (i : ℕ) := if i < 364 then x i else 0
def corrections (x y : Word) (i : ℕ) :=
  if i < l then forward x i else if i < 2*l then forward y (i-l) else 0

def fix (z : ℤ) (x y : Word) := C (3*z)*J + C 9 * poly m (corrections x y)

theorem at_fix (z : ℤ) (x y : Word) (hi : i < l) :
    fst (fix z x y) i = 3*z+9*forward x i ∧
    snd (fix z x y) i = -(3*z)+9*forward y i := by
  have g := cross hi
  have u : i < m := by unfold l m at *; omega
  have v : i+l < m := by unfold l m at *; omega
  have w : i+2*l < m := by unfold l m at *; omega
  have e : corrections x y (i+l) = forward y i := by
    rw [corrections,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  have p : corrections x y (i+2*l)=0 := by
    rw [corrections,if_neg (by omega),if_neg (by omega)]
  have t : corrections x y i=forward x i := if_pos hi
  unfold fst snd at *
  simp only [fix,map_add,scalar_slot,direct_slot _ u,direct_slot _ v,direct_slot _ w,t,e,p]
  rw [show slot m i J=1+slot m (i+2*l) J by omega,
      show slot m (i+l) J= -1+slot m (i+2*l) J by omega]
  constructor <;> ring

end Little

end
end Shortest.Frequency
