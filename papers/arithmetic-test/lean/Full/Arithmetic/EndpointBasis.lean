import Arithmetic.GramSolve
import Arithmetic.Spectrum
import Arithmetic.Projection

/-! Expansion in the orthonormal basis with one common coefficient vector
for every frequency evaluation. This includes evaluation at the endpoint zero. -/
namespace Arithmetic.Legendre
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {m k b N : ℕ} {s : Finset ℕ} {P : ℂ[X]} {z : ℂ}

def expansion (x : Index m k → ℂ) (f : ℂ → ℂ) (u : ℝ) :=
  ∑ j, f (root j) * ((eval u (L (level j)):ℝ):ℂ) * x j

theorem expansion_add (x y : Index m k → ℂ) (f : ℂ → ℂ) (u : ℝ) :
    expansion (x+y) f u = expansion x f u + expansion y f u := by
  simp only [expansion,Pi.add_apply,mul_add,sum_add_distrib]

theorem expansion_sum {ι : Type} [Fintype ι] (x : ι → Index m k → ℂ) (f : ℂ → ℂ) (u : ℝ) :
    expansion (∑ i, x i) f u = ∑ i, expansion (x i) f u := by
  simp only [expansion,sum_apply,mul_sum]
  exact sum_comm

theorem expansion_single (i : Index m k) (c : ℂ) (f : ℂ → ℂ) (u : ℝ) :
    expansion (fun j => if j = i then c else 0) f u =
      f (root i) * ((eval u (L (level i)):ℝ):ℂ) * c := by
  simp [expansion,mul_ite]

theorem basis_term (i : Index m k) (c : ℂ) (f : ℂ → ℂ) (u : ℝ) :
    expansion (fun j => if j = i then c else 0) f u =
      f (root i) * eval (u:ℂ) (C c * (L (level i)).map rC) := by
  have he : eval (u:ℂ) ((L (level i)).map rC) = ((eval u (L (level i)):ℝ):ℂ) :=
    by simpa only [eval_map] using (eval₂_at_apply (p:=L (level i)) rC u)
  rw [expansion_single,eval_mul,eval_C,he]
  ring

theorem pick_index (hs : s ⊆ extra m k) (hz : z ∈ nodes s)
    {d : ℕ} (hd : d ≤ nodeCap m k (orderOf z)) :
    ∃ i : Index m k, root i = z ∧ level i = d := by
  obtain ⟨he,hp,hr⟩ := node_root hz
  have h : d < Grid.depth m k (k+1) (orderOf z) := by
    unfold Grid.depth
    unfold nodeCap at hd
    split_ifs at hd ⊢ <;> omega
  exact ⟨⟨⟨orderOf z,insert_subset_insert 1 hs he⟩,
    ⟨d,h⟩,⟨z,(mem_primitiveRoots hp).mpr hr⟩⟩,rfl,rfl⟩

theorem lower_degree {P : ℂ[X]} {d : ℕ} (hp : P.degree < ((d+1:ℕ) : WithBot ℕ)) :
    ∃ c : ℂ, (P - C c * (L d).map rC).degree < (d : WithBot ℕ) := by
  let Q := (L d).map rC
  have hn : Q.coeff d ≠ 0 := by
    rw [show Q = _ from rfl,coeff_map]
    exact (map_ne_zero_iff rC Complex.ofReal_injective).mpr (L_positive d).ne'
  refine ⟨P.coeff d / Q.coeff d,(degree_lt_iff_coeff_zero _ _).mpr ?_⟩
  intro i hi
  rw [coeff_sub,coeff_C_mul]
  rcases hi.eq_or_lt with rfl|hl
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have hp₀ := (degree_lt_iff_coeff_zero _ _).mp hp i (by omega)
  have hx : Q.coeff i = 0 := by
    rw [show Q = _ from rfl,coeff_map,coeff_eq_zero_of_natDegree_lt (by rwa [L_degree]),map_zero]
  rw [hp₀,hx,mul_zero,sub_zero]

theorem single_expansion {a : ℕ} (hs : s ⊆ extra m k) (hz : z ∈ nodes s)
    (ha : a ≤ nodeCap m k (orderOf z)+1) (hp : P.degree < (a : WithBot ℕ)) :
    ∃ x : Index m k → ℂ, ∀ (f : ℂ → ℂ) (u : ℝ),
      expansion x f u = f z * eval (u:ℂ) P := by
  induction a generalizing P with
  | zero =>
    have he : P = 0 := by
      ext i
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero _ _).mp hp i (Nat.zero_le _)
    exact ⟨0,fun _ _ => by simp [expansion,he]⟩
  | succ a ih =>
    obtain ⟨i,hi,hl⟩ := pick_index hs hz (show a ≤ nodeCap m k (orderOf z) by omega)
    obtain ⟨c,hc⟩ := lower_degree hp
    obtain ⟨x,hx⟩ := ih (by omega) hc
    refine ⟨x + fun j => if j = i then c else 0,fun f u => ?_⟩
    rw [expansion_add,hx,basis_term,hi,hl,eval_sub]
    ring

end
end Arithmetic.Legendre
