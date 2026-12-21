import Sw.SmallAlter
import Sw.SmallTuned
import Sw.Enlarged

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

open Reflection
variable {n d r k i : ℕ} {u f g : Word} {F : ℤ[X]} {a : ℤ}

theorem altered_signs (h : 2*d ≤ n) (s : Signs n f) (p : Follows (range d) u f)
    (a : Odd r → Signed n (-1) f) :
    Signs n (alter n d r u f) := by
  intro i hi
  by_cases b : i < d
  · have z : ¬turn n i < d := by unfold turn; omega
    rw [alter,part,part,if_pos b,if_neg z,←p i (mem_range.mpr b),mul_zero,add_zero]
    rcases s i hi with y|y <;> omega
  rw [alter,part,if_neg b,zero_add]
  by_cases c : turn n i < d
  · rw [part,if_pos c,←p _ (mem_range.mpr c)]
    by_cases o : Odd r
    · rw [tip,if_pos o,a o i hi]
      rcases s i hi with y|y <;> omega
    rw [tip,if_neg o,zero_mul,mul_zero,sub_zero]
    exact s _ hi
  rw [part,if_neg c,mul_zero,mul_zero,sub_zero]
  exact s _ hi

theorem altered_flip (o : Odd r) (a : Signed n (-1) f) (d : ℕ) (u : Word) :
    Signed n (-1) (alter n d r u f) := by
  intro i hi
  rw [alter,alter,turn_turn hi,a _ hi,tip,if_pos o]
  ring

theorem impose (hi : r < 24000) (s : Signs (2^r) u) :
    ∃ f, Signs small f ∧ Exact small H f ∧ Signed small (-1) f ∧ Follows (range (2^r)) u f := by
  obtain ⟨B,w,a,p⟩ := high_ready (by decide : 33600000 ≤ H) le_rfl
  have b : 2^300 * 2^r ≤ small := by
    rw [←pow_add]
    exact large_enough (by omega)
  have e : 2*2^r ≤ small := le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^300)) b
  have req : Requests small (range (2^r)) u :=
    ⟨range_mono (by omega),fun _ i => s _ (mem_range.mp i),by rwa [card_range]⟩
  have c : Consistent small H (range (2^r)) u := by
    intro i j k
    rw [mem_range] at j k
    unfold turn at k
    omega
  have deg : H+1+4*frame3.U^2 ≤ 2^55 := by decide
  obtain ⟨f,t,z,_,v,w⟩ := a.choose_flip (large_enough (by decide)) deg
    (small_survey (by decide) (by decide) size) (by decide) even_size
    (flipped enough classes) (p (by decide)) req c
  exact ⟨f,t,z,(prescribed_odd (by decide : Odd H)).mp v,w⟩

theorem low_supply (hi : r < 24000) : Supplied small r := by
  obtain ⟨u,s,z,_,_⟩ := thue r
  obtain ⟨f,t,e,a,p⟩ := impose hi s
  have h : 2*2^r ≤ small := by
    rw [←pow_succ']
    exact large_enough (by omega)
  have k : r+1 ≤ H := by unfold H; omega
  exact ⟨_,altered_signs h t p (fun _ => a),
    altered_exact (by omega) (e.1.lower k) z,fun o => altered_flip o a _ _⟩

theorem all_orders (hi : r ≤ H) : Supplied small r := by
  rcases lt_or_ge r 24000 with a|a
  · exact low_supply a
  exact middle a hi

end Little

end
end Shortest.Frequency
