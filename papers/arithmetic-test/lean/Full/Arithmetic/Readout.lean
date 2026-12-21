import Arithmetic.Columns
import Arithmetic.Lift
import Arithmetic.CountSigns

/-! Reading exact order and a specified remainder from a table hit. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k b : ℕ} {P Q H V G : ℤ[X]} {r : Bool} {a : ℝ} {f : Bits n}

/-- An additional factor at one fixes the first potentially nonzero moment. -/
def tablePoly (P V : ℤ[X]) := (X-1) * (P*V)

theorem table_monic (hp : P.Monic) (hv : V.Monic) : (tablePoly P V).Monic := by
  have hx : (X-1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  exact hx.mul (hp.mul hv)

theorem table_dvd (P V : ℤ[X]) : P * V ∣ tablePoly P V := dvd_mul_left _ _

theorem table_reciprocal (hp : P.reverse = C ((-1:ℤ)^k) * P)
    (hv : V.reverse = V) : (tablePoly P V).reverse = C ((-1:ℤ)^(k+1)) * tablePoly P V := by
  have hx : (X-1 : ℤ[X]).reverse = -(X-1) := by simpa using reverse_difference 1
  rw [tablePoly,reverse_mul_of_domain,reverse_mul_of_domain,hx,hp,hv,pow_succ,
    _root_.map_mul,_root_.map_neg,_root_.map_one]
  ring

theorem table_stronger (h : (X-1)^k ∣ P) (V : ℤ[X]) :
    (X-1)^(k+1) ∣ tablePoly P V := by
  rw [pow_succ']
  exact mul_dvd_mul_left _ (h.trans (dvd_mul_right _ _))

theorem Lift.readout (h : Lift n k r P V G H)
    (hp : (X-1)^k ∣ P) (he : ¬ (X-1)^(k+1) ∣ H)
    (hd : tablePoly P V ∣ Obstruction.polynomial n (signs f) - H)
    (hs : Mirror n k (signs f) ↔ r = true) : Witness n k r P V G f := by
  have hq : P*V ∣ Obstruction.polynomial n (signs f) - P*G := by
    simpa using dvd_add ((table_dvd _ _).trans hd) h.2.2.1
  have hk : Obstruction.Order n (signs f) k := by
    apply Symmetry.divisibility.mpr
    apply hp.trans
    have := dvd_add ((dvd_mul_right _ _).trans hq) (dvd_mul_right P G)
    simpa using this
  refine ⟨⟨hk,fun hz => he ?_⟩,hs,hq⟩
  have hsuc : Obstruction.Order n (signs f) (k+1) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
    · exact hk i hlt
    · exact hEq.symm ▸ hz
  simpa using dvd_sub (Symmetry.divisibility.mp hsuc) ((table_stronger hp V).trans hd)

namespace Fourier
open Biased

def restrictTo {R : Type} (n : ℕ) (u : ℕ → R) : Fin n → R := fun i => u i

def extendTo {R : Type} [Zero R] {n : ℕ} (u : Fin n → R) : ℕ → R :=
  fun i => if h : i < n then u ⟨i,h⟩ else 0

@[simp] theorem extendTo_fin {R : Type} [Zero R] (u : Fin n → R) (i : Fin n) :
    extendTo u i = u i := dif_pos i.isLt

theorem cast_coord (hp : P.Monic) (j i : ℕ) :
    ((coord P j i : ℤ) : ℝ) = coord (P.map toReal) j i := (coord_map hp toReal j i).symm

theorem target_coeff (hH : H.natDegree < n) (P : ℤ[X]) (i : Fin P.natDegree) :
    target (plain n P) (restrictTo n H.coeff) i = (H %ₘ P).coeff i := by
  rw [coeff_mod _ hH]
  exact Fin.sum_univ_eq_sum_range (fun j => H.coeff j * coord P j i) n

theorem output_coeff (P : ℤ[X]) (f : Bits n) (i : Fin P.natDegree) :
    output (plain n P) f i = (Obstruction.polynomial n (signs f) %ₘ P).coeff i := by
  change _ = (wordPoly ℤ n (signs f) %ₘ P).coeff _
  rw [coeff_mod_word,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by simp [signs,plain,sign]

theorem Hit.dvd (hp : P.Monic) (hH : H.natDegree < n)
    (h : Hit (plain n P) (restrictTo n H.coeff) f) :
    P ∣ Obstruction.polynomial n (signs f) - H := by
  apply rem_ext hp
  intro i
  rw [← output_coeff P f i,← target_coeff hH P i]
  exact h i

theorem target_match (hp : P.Monic) (hH : H.natDegree < n)
    {w : ℕ → ℝ} (hd : P.map toReal ∣ wordPoly ℝ n w - H.map toReal)
    (i : Fin P.natDegree) :
    (target (plain n P) (restrictTo n H.coeff) i : ℝ) =
      ∑ j : Fin n, w j * ((plain n P j i:ℤ) : ℝ) := by
  rw [target_coeff hH]
  change toReal _ = _
  rw [← coeff_map,map_modByMonic toReal hp,← coeff_mod_congr (hp.map toReal) hd,
    coeff_mod_word,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by rw [plain,cast_coord hp]

theorem recurs_match {w u : ℕ → ℝ} (hH : H.natDegree < n)
    (hd : P.map toReal ∣ wordPoly ℝ n w - H.map toReal)
    (hu : Recurs n (P.map toReal) u) :
    ∑ j ∈ range n, w j * u j = ∑ j ∈ range n, (H.coeff j:ℝ) * u j := by
  have hw : (wordPoly ℝ n w).natDegree < n := (word_degree n w).trans_lt (by omega)
  have he := hu.vanishes _ ((natDegree_sub_le _ _).trans_lt
    (max_lt hw (natDegree_map_le.trans_lt hH))) hd
  rw [drive_sub,Pi.sub_apply,sub_eq_zero,drive_range _ _ _ hw,
    drive_range _ _ _ (natDegree_map_le.trans_lt hH)] at he
  simp only [zero_add,coeff_map] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun j hj => by rw [word_coeff _ (mem_range.mp hj)]

end Fourier
end
end Arithmetic
