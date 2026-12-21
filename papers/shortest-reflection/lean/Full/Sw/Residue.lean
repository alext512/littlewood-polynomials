import Sw.Tone

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d D b i : ℕ} {u : Seq ℂ} {F T P : ℤ[X]}

def Integral (u : Seq ℂ) : Prop := ∀ j, ∃ t : ℤ, u j = t

theorem Integral.op (h : Integral u) (A : ℤ[X]) : Integral (act A u) := by
  choose v hv using h
  have g : u = fun j => (v j:ℂ) := funext hv
  rw [g,act_cast]
  exact fun j => ⟨_,rfl⟩

theorem Integral.large (h : Integral u) (hu : u i ≠ 0) : 1 ≤ ‖u i‖ := by
  obtain ⟨t,ht⟩ := h i
  rw [ht] at hu ⊢
  have ne : t ≠ 0 := by exact_mod_cast hu
  have g : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ne
  have e : (1:ℝ) ≤ t.natAbs := by exact_mod_cast g
  rw [Int.cast_natAbs,Int.cast_abs] at e
  simpa only [Complex.norm_intCast] using e

theorem residue (h : act (phi d) u = 0) (e : phi d ∣ C (D:ℤ) - F*T) :
    act F (act T u) = act (C (D:ℤ)) u := by
  have g := act_kill e h
  rw [act_sub,sub_eq_zero,act_mul] at g
  exact g.symm

theorem preserve (h : act (phi d) u = 0) (hu : u ≠ 0) (pd : 0 < D)
    (e : phi d ∣ C (D:ℤ) - F*T) : act T u ≠ 0 := by
  intro eq
  have g := residue h e
  rw [eq,act_nil] at g
  apply hu
  funext j
  have y := congrFun g.symm j
  rw [act_C,Pi.zero_apply] at y
  exact (mul_eq_zero.mp y).resolve_left (by exact_mod_cast pd.ne')

theorem keep_paying (h : act (phi d) u = 0) (hu : u ≠ 0) (pd : 0 < D)
    (e : Pays d P D) : act P u ≠ 0 := by
  obtain ⟨T,ht⟩ := e
  rw [mul_comm] at ht
  exact preserve h hu pd ht

theorem others (hd : 0 < d) {s : Finset ℕ} (h : ∀ i ∈ s, 0 < i ∧ i ≠ d)
    (f : ℕ → ℕ) :
    Pays d (∏ i ∈ s, phi i^f i) (∏ i ∈ s, price d i (f i)) ∧
    0 < ∏ i ∈ s, price d i (f i) :=
  ⟨Pays.multi (fun i hi => (choice hd (h i hi).1 (h i hi).2 _).1),
    prod_pos (fun i hi => (choice hd (h i hi).1 (h i hi).2 _).2)⟩

theorem split_delta (hd : 0 < d) : ∃ R : ℤ[X], delta d = R*phi d ∧
    ∃ B, 0 < B ∧ Pays d R B := by
  have h := others hd (s:=d.divisors.erase d)
    (fun i hi => ⟨Nat.pos_of_mem_divisors (mem_erase.mp hi).2,(mem_erase.mp hi).1⟩)
    (fun _ => 1)
  simp only [pow_one] at h
  refine ⟨∏ i ∈ d.divisors.erase d, phi i,?_,_,h.2,h.1⟩
  rw [prod_erase_mul _ _ (Nat.mem_divisors_self _ hd.ne')]
  exact (prod_cyclotomic_eq_X_pow_sub_one hd ℤ).symm

end
end Shortest.Frequency
