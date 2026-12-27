import LocalXII.Vector
import LocalXII.Reciprocal

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n : ℕ} {L G : ℤ[X]}

abbrev mirror (G : ℤ[X]) (n : ℕ) := action G (fun i => n-1-i)
abbrev mirrorZ (G : ℤ[X]) (n : ℕ) := actionZ G (fun i => n-1-i)

theorem reflect_sum {ι : Type} {R : Type} [CommRing R] (f : ι → R[X]) (S : Finset ι)
    (a : ℕ) : reflect a (∑ i ∈ S, f i) = ∑ i ∈ S, reflect a (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,reflect_add,ih,sum_insert hi]

theorem reflect_pack {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
    reflect (n-1) (pack n f) = ∑ i ∈ range n, C (f i) * X^(n-1-i) := by
  rw [pack,reflect_sum]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [reflect_C_mul_X_pow,revAt_le (by omega)]

theorem mirror_vec (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    {i : ℕ} (hi : i < n) :
    mirror G n (vec G i) = vec G (n-1-i) := by
  refine action_value g size ?_ hi
  intro c zero
  have pos := (g.rank h).1.trans_le size
  have zd := (pref_zero_iff h g c n).mp zero
  have e := reflect_dvd (reverse_closed h g) zd
    (Nat.le_sub_one_of_lt (pack_width pos c))
  rw [reflect_pack] at e
  exact (comb_zero g h _ _ _).mpr e

theorem mirror_invol (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    (x : Vec G) : mirror G n (mirror G n x) = x := by
  change mirror G n (∑ i : Fin G.natDegree, x i • vec G (n-1-i.val)) = x
  rw [map_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (vec_start g x)
  have := i.isLt.trans_le size
  rw [map_smul,mirror_vec h g size (by omega),show n-1-(n-1-i.val) = i.val by omega]

/-- Reflection of an arbitrary prefix. -/
theorem reflected_pref (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    (f : ℕ → ℝ) (s : ℝ) (sym : ∀ i < n, f (n-1-i) = s * f i) (b : ℕ) (hb : b ≤ n) :
    pref G f n = pref G f (n-b) + s • mirror G n (pref G f b) := by
  have rev : seg G (n-b) b f = s • mirror G n (pref G f b) := by
    unfold seg pref
    rw [map_sum,smul_sum,← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have il := mem_range.mp hi
    rw [show n-b+(b-1-i) = n-1-i by omega,sym i (by omega),
      map_smul,mirror_vec h g size (by omega),mul_smul]
  exact (congrArg (pref G f) (Nat.sub_add_cancel hb)).symm.trans
    ((pref_add _ _ _ _).trans (congrArg (_+·) rev))

end
end LocalXII
