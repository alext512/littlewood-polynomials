import LocalXII.ClearD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

def foldedColumn (P : ℤ[X]) (n : ℕ) (mode : Option ℤ) (i : ℕ) :=
  mix n (X^i) mode %ₘ P

theorem rems (_hp : P.Monic) (S : Finset ℕ) (f : ℕ → ℤ[X]) :
    (∑ i ∈ S, f i)%ₘ P = ∑ i ∈ S, f i%ₘ P := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,zero_modByMonic]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,add_modByMonic _ _,ih]

theorem mix_sum (n : ℕ) (mode : Option ℤ) (S : Finset ℕ) (f : ℕ → ℤ[X]) :
    mix n (∑ i ∈ S, f i) mode = ∑ i ∈ S, mix n (f i) mode := by
  induction S using Finset.induction_on with
  | empty => cases mode <;> simp [mix]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,mix_add,ih]

theorem folded_values (hp : P.Monic) (hV : Binary P Q) (n i : ℕ) (mode : Option ℤ) :
    (mix n Q mode %ₘ P).coeff i =
      ∑ t ∈ range P.natDegree, Q.coeff t * (foldedColumn P n mode t).coeff i := by
  have eq : pack P.natDegree Q.coeff = Q := by
    ext j
    exact pack_zeros _ hV.1 j
  rw [← eq,pack,mix_sum,rems hp,finset_sum_coeff]
  refine sum_congr rfl fun t ht => ?_
  rw [show (∑ j ∈ range P.natDegree, C (Q.coeff j) * X^j) = Q from eq,mix_scale]
  rcases hV.2 t with e|e <;> simp [e,foldedColumn]

def System (P T Q : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  ∀ i < P.natDegree, (4:ℤ) ∣ ((T-blank n mode)%ₘ P).coeff i -
    2 * ∑ t ∈ range P.natDegree, Q.coeff t * (foldedColumn P n mode t).coeff i

theorem four_iff (short : Short P K) : (4:ℤ[X]) ∣ K ↔
    ∀ i < P.natDegree, (4:ℤ) ∣ K.coeff i := by
  rw [show (4:ℤ[X]) = C 4 by rw [map_ofNat],C_dvd_iff_dvd_coeff]
  exact ⟨fun h i _ => h i,fun h i => by
    rcases lt_or_ge i P.natDegree with hi|hi
    · exact h i hi
    · rw [short i hi]; exact dvd_zero _⟩

theorem solve_iff (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ)
    (hQ : Binary P Q) :
    Solve P T n mode Q ↔ System P T Q n mode := by
  rw [Solve,and_iff_right hQ,debt,four_iff (short_rem hp _)]
  rw [lifted,mix_two,← sub_sub,sub_modByMonic,rem_add hp]
  simp only [System,coeff_sub,two_mul,coeff_add,folded_values hp hQ]

end Input

end
end LocalXII
