import LocalXII.CanonicalD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

theorem full_rows (hp : P.Monic) :
    Agree P (pack n H) (pack n W) ↔
      ∀ j : Fin P.natDegree, (∑ i : Fin n, W i * (column P i j : ℝ)) =
        ((pack n H %ₘ P).coeff j.val:ℝ) := by
  let Q := P.map toReal
  have hq : Q.Monic := hp.map _
  have extn (A B : ℝ[X]) : A %ₘ Q = B %ₘ Q ↔
      ∀ j : Fin P.natDegree, (A%ₘ Q).coeff j.val = (B%ₘ Q).coeff j.val := by
    refine ⟨fun h j => by rw [h],fun h => ?_⟩
    ext j
    by_cases hj : j < P.natDegree
    · exact h ⟨j,hj⟩
    have le : Q.degree ≤ j := degree_le_natDegree.trans
      (by exact_mod_cast natDegree_map_le.trans (not_lt.mp hj))
    rw [coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt A hq).trans_le le),
      coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt B hq).trans_le le)]
  rw [Agree,← modByMonic_eq_zero_iff_dvd hq,sub_modByMonic,sub_eq_zero,extn]
  refine forall_congr' fun j => ?_
  have eq := congrFun (Compression.vector P hp W n) j
  change (pack n W %ₘ Q).coeff j.val = _ at eq
  rw [eq,show (pack n H).map toReal %ₘ Q = (pack n H %ₘ P).map toReal from
    (Polynomial.map_modByMonic toReal hp).symm,coeff_map,pref,Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => W i * (column P i j:ℝ))]
  rfl

def wall (mode : Option ℤ) (i j : Fin n) : ℤ :=
  match mode with
  | none => 0
  | some σ => (if i = j.rev then 1 else 0) - (if i = j then σ else 0)

def matrix (P : ℤ[X]) (mode : Option ℤ) (a : ℕ) (i : Fin n) :
    Fin P.natDegree ⊕ Fin n → ℤ
  | Sum.inl t => (a:ℤ)*column P i t
  | Sum.inr j => wall mode i j

def rhs (n : ℕ) (P T : ℤ[X]) (b : ℕ) : Fin P.natDegree ⊕ Fin n → ℤ
  | Sum.inl t => (b:ℤ)*T.coeff t
  | Sum.inr _ => 0

def mirrors (mode : Option ℤ) (x : Fin n → ℝ) : Prop :=
  ∀ σ, mode = some σ → ∀ j, x j.rev = σ * x j

theorem row_left (j : Fin P.natDegree) :
    productRow (matrix P mode a) x (Sum.inl j) =
      (a:ℝ) * ∑ i : Fin n, x i * (column P i j : ℝ) := by
  rw [productRow,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [matrix,Int.cast_mul,Int.cast_natCast]
  ring

theorem wall_iff :
    (∀ i : Fin n, productRow (matrix P mode a) x (Sum.inr i) = 0) ↔ mirrors mode x := by
  cases mode with
  | none => simp [productRow,matrix,wall,mirrors]
  | some σ =>
    have eq (j : Fin n) : productRow (matrix P (some σ) a) x (Sum.inr j) =
        x j.rev - (σ:ℝ)*x j := by
      simp [productRow,matrix,wall,mul_sub,sum_sub_distrib,mul_comm]
    simp only [eq,sub_eq_zero,mirrors,Option.some.injEq,forall_eq']

end Full

end
end LocalXII
