import SignReserve.Window

namespace SignReserve
open Finset Polynomial
noncomputable section

abbrev ZV (r : ℕ) := Fin r → ℤ
abbrev RV (r : ℕ) := Fin r → ℝ
variable {r n : ℕ}

def toR (z : ZV r) : RV r := fun j => (z j : ℝ)
def realCol (V : ℕ → ZV r) (i : ℕ) := toR (V i)

theorem toR_inj : Function.Injective (toR (r:=r)) := by
  intro v w h
  ext j
  exact_mod_cast (show (v j : ℝ) = w j from congrFun h j)

@[simp] theorem toR_zero : toR (0 : ZV r) = 0 := by ext; simp [toR]
@[simp] theorem toR_add (v w : ZV r) : toR (v+w) = toR v + toR w := by ext; simp [toR]
@[simp] theorem toR_sub (v w : ZV r) : toR (v-w) = toR v - toR w := by ext; simp [toR]
@[simp] theorem toR_smul (c : ℤ) (v : ZV r) : toR (c • v) = (c:ℝ) • toR v := by
  ext; simp [toR]
@[simp] theorem toR_sum {ι : Type} (s : Finset ι) (V : ι → ZV r) :
    toR (∑ i ∈ s, V i) = ∑ i ∈ s, toR (V i) := by
  ext; simp [toR,sum_apply]

/-- Column in the power basis, truncated to exactly the degree of G. -/
def column (G : ℤ[X]) (i : ℕ) : ZV G.natDegree := fun j => ((X^i) %ₘ G).coeff j.val

variable {L G : ℤ[X]} {d : ℕ}

theorem init_col (g : GcdOf L d G) {i : ℕ} (hi : i < G.natDegree) (j : Fin G.natDegree) :
    column G i j = if i = j.val then 1 else 0 := by
  have sm : (X^i : ℤ[X]).degree < G.degree := degree_lt_degree (by rw [natDegree_X_pow]; exact hi)
  rw [column, (modByMonic_eq_self_iff g.monic).mpr sm, coeff_X_pow]
  simp only [eq_comm]

theorem basis_start (g : GcdOf L d G) (v : ZV G.natDegree) :
    ∑ i : Fin G.natDegree, v i • column G i.val = v := by
  ext j
  simp [sum_apply, init_col g (Fin.isLt _),← Fin.ext_iff]

theorem comb_width (g : GcdOf L d G) (h : Signed L d)
    {ι : Type} (B : Finset ι) (f : ι → ℕ) (c : ι → ℝ) :
    (∑ i ∈ B, C (c i) * lifts ℝ (X^(f i) %ₘ G)).natDegree < G.natDegree := by
  apply small_sum (g.rank h).1
  intro i _
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  rw [lift_degree]
  apply natDegree_modByMonic_lt _ g.monic
  intro e
  have := (g.rank h).1
  rw [e,natDegree_one] at this
  omega

theorem comb_zero (g : GcdOf L d G) (h : Signed L d)
    {ι : Type} (B : Finset ι) (f : ι → ℕ) (c : ι → ℝ) :
    (∑ i ∈ B, c i • realCol (column G) (f i)) = 0 ↔
      lifts ℝ G ∣ ∑ i ∈ B, C (c i) * X^(f i) := by
  let R (i : ι) := X^(f i) %ₘ G
  let P := ∑ i ∈ B, C (c i) * lifts ℝ (R i)
  have short : P.natDegree < G.natDegree := comb_width g h B f c
  have coeff (k : Fin G.natDegree) :
      P.coeff k.val = (∑ i ∈ B, c i • realCol (column G) (f i)) k := by
    simp only [P,finset_sum_coeff,coeff_C_mul,lift_coeff,sum_apply,Pi.smul_apply,smul_eq_mul,
      realCol,toR,column,R]
  have sub : lifts ℝ G ∣ (∑ i ∈ B, C (c i) * X^(f i)) - P := by
    unfold P
    rw [← sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have e : G ∣ X^(f i) - R i :=
      ⟨X^(f i) /ₘ G, sub_eq_of_eq_add' (modByMonic_add_div _ g.monic).symm⟩
    have ev := Polynomial.map_dvd (algebraMap ℤ ℝ) e
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at ev
    exact ev
  constructor
  · intro eq
    have zero : P = 0 := by
      ext k
      by_cases hk : k < G.natDegree
      · have val := coeff ⟨k,hk⟩
        rw [eq] at val
        simpa using val
      · rw [coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
    rwa [zero,sub_zero] at sub
  · intro dv
    have dvd : lifts ℝ G ∣ P := (dvd_sub_right dv).mp sub
    have zero : P = 0 := by
      by_contra pn
      have deg := natDegree_le_of_dvd dvd pn
      rw [lift_degree] at deg
      exact not_le.mpr short deg
    ext k
    rw [← coeff k,zero,coeff_zero,Pi.zero_apply]

theorem drop_shift {K : Type} [Field K] {F P : K[X]} (nz : F.coeff 0 ≠ 0)
    (a : ℕ) : F ∣ X^a * P ↔ F ∣ P := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,← ih]
    constructor
    · rintro ⟨u,eq⟩
      have xv : X ∣ F*u := eq ▸ dvd_mul_right _ _
      have no : ¬ X ∣ F := mt X_dvd_iff.mp nz
      obtain ⟨v,rfl⟩ := (prime_X.dvd_or_dvd xv).resolve_left no
      exact ⟨v,mul_left_cancel₀ X_ne_zero (eq.trans (mul_left_comm _ _ _))⟩
    · exact fun h => dvd_mul_of_dvd_right h _

end
end SignReserve
