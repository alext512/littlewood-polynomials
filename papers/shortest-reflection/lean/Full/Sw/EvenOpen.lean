import Sw.Symmetric
import Sw.Alignment
import Sw.AllEntries

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

def SymCycle (n r q : ℕ) (S : ℤ[X]) : Prop :=
  S.natDegree < n ∧ X^q-1 ∣ S-flipAt (n-1) r S

theorem SymCycle.move (z : SymCycle n r q S) (p : 0 < q)
    (len : F.natDegree < n) (h : X^q-1 ∣ S-F) :
    X^q-1 ∣ S-flipAt (n-1) r F := by
  have g : (S-F).natDegree ≤ n-1 :=
    (natDegree_sub_le ..).trans (max_le (Nat.le_sub_one_of_lt z.1) (Nat.le_sub_one_of_lt len))
  have a : X^q-1 ∣ flipAt (n-1) r (S-F) := dvd_mul_of_dvd_right
    (mirror_div h g (cycle_ne p) (by rw [flip_power,dvd_neg])) _
  rw [flipAt_sub] at a
  simpa only [sub_add_sub_cancel] using dvd_add z.2 a

theorem Parity.flip_gap (o : Parity n F) (l : F.natDegree < n) (r : ℕ) :
    C (2:ℤ) ∣ F-flipAt (n-1) r F := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub,flipAt,coeff_C_mul,coeff_reflect]
  by_cases h : i < n
  · rw [revAt_le (by omega : i ≤ n-1)]
    obtain ⟨x,hx⟩ := o.sign i h
    obtain ⟨y,hy⟩ := o.sign (n-1-i) (by omega)
    rcases Reflection.sign_cases r with a|a <;> rw [a] <;> omega
  rw [revAt_eq_self_of_lt (by omega : n-1 < i),
    coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i),mul_zero,sub_zero]
  exact dvd_zero _

theorem Admitted.symmetric (a : Admitted s n r S) (z : SymCycle n r s.Q S) :
    ∃ G, Opened s n r S G ∧ G=flipAt (n-1) r G := by
  obtain ⟨F,b,l,p,t⟩ := a.odd
  have m : s.beginning r ∣ flipAt (n-1) r F := dvd_mul_of_dvd_right
    (mirror_div b (Nat.le_sub_one_of_lt l) (s.beginning_monic r).ne_zero
      (by rw [s.flip]; exact dvd_mul_left ..)) _
  have g : s.guard r ∣ F-flipAt (n-1) r F := by
    refine s.guard_div (dvd_sub b m) ((cyclotomic.dvd_X_pow_sub_one s.Q ℤ).trans ?_)
    convert dvd_sub (z.move s.qpos l t) t using 1
    ring
  obtain ⟨G,len,ev,d,h⟩ := symmetrical (s.guard_monic r) (s.guard_flip r)
    (Nat.le_sub_one_of_lt l) g (p.flip_gap l _)
  have f : phi s.Q ∣ S-F := (cyclotomic.dvd_X_pow_sub_one s.Q ℤ).trans t
  refine ⟨G,⟨?_,?_,by omega,?_⟩,h⟩
  · simpa only [sub_sub_cancel] using dvd_sub b ((dvd_mul_right _ (phi s.Q)).trans d)
  · unfold Parity at p ⊢
    convert dvd_sub p ev using 1
    ring
  · simpa only [sub_add_sub_cancel] using dvd_add f ((dvd_mul_left _ (s.beginning r)).trans d)

end
end Shortest.Frequency
