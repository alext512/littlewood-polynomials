import SignReserve.Column
import SignReserve.Dilation
import SignReserve.Round
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace SignReserve
open Finset Polynomial
noncomputable section

def grid (q u a i : ℕ) := (a+i)*q^u
def block (r q u a : ℕ) (i : Fin r) := grid q u a i

variable {L G : ℤ[X]} {d r q : ℕ}

theorem grid_kernel (g : GcdOf L d G) (h : Signed L d)
    (hq : q.Prime) (big : d < q) (u a w : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ range w, c i • realCol (column G) (grid q u a i)) = 0 ↔
      lifts ℝ G ∣ pack w c := by
  rw [comb_zero g h (range w) (grid q u a)]
  simp only [grid,← shift_pack]
  have no : (lifts ℝ G).coeff 0 ≠ 0 := by
    rw [lift_coeff]
    exact_mod_cast g.nz h
  rw [drop_shift no]
  refine ⟨g.invert h hq big u,fun dvd => ?_⟩
  exact (g.stable h ℝ (pow_pos hq.pos u)).trans ((expand ℝ (q^u)).toRingHom.map_dvd dvd)

theorem block_independent (g : GcdOf L d G) (h : Signed L d)
    (hq : q.Prime) (big : d < q) (u a : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin G.natDegree => realCol (column G) (block _ q u a i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c eq i
  let f (k : ℕ) := if hk : k < G.natDegree then c ⟨k,hk⟩ else 0
  have E : ∑ k ∈ range G.natDegree, f k • realCol (column G) (grid q u a k) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [f,dif_pos (Fin.isLt _),Fin.eta,block] using eq
  have div := (grid_kernel g h hq big u a _ _).mp E
  have zero : pack G.natDegree f = 0 := by
    by_contra ne
    have low := natDegree_le_of_dvd div ne
    rw [lift_degree] at low
    exact not_le.mpr (pack_width (g.rank h).1 f) low
  have coeff := pack_coeff f i.isLt
  rw [zero,coeff_zero] at coeff
  simpa [f] using coeff.symm

theorem basis_expansion {B : Fin r → RV r} (ind : LinearIndependent ℝ B)
    (v : RV r) : ∃ c : Fin r → ℝ, ∑ i, c i • B i = v := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent ind
  exact ⟨fun i => b.repr v i, by simpa only [b,coe_basisOfPiSpaceOfLinearIndependent] using (b.sum_repr v)⟩

/-- All integral and real hypotheses here refer to the very same progression. -/
theorem grid_round {w : ℕ} (large : W d ≤ w) (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (big : d < q) (u a : ℕ) (x : ZV G.natDegree)
    (integer : ∃ z : ℕ → ℤ, ∑ i ∈ range w, z i • column G (grid q u a i) = x)
    (small : ∃ f : ℕ → ℝ, (∀ i < w, |f i| ≤ (slack d : ℝ)) ∧
        ∑ i ∈ range w, f i • realCol (column G) (grid q u a i) = toR x) :
    ∃ c : ℕ → ℤ, (∀ i < w, |c i| ≤ (bound d w : ℤ)) ∧
        ∑ i ∈ range w, c i • column G (grid q u a i) = x := by
  obtain ⟨z,hz⟩ := integer
  obtain ⟨f,hf,ef⟩ := small
  have ez := congrArg toR hz
  simp only [toR_sum,toR_smul] at ez
  let b (i : ℕ) := (z i : ℝ) - f i
  have e : ∑ i ∈ range w, b i • realCol (column G) (grid q u a i) = 0 := by
    simp only [b,sub_smul,sum_sub_distrib,ef]
    exact sub_eq_zero.mpr ez
  obtain ⟨Q,dv,deg,approx⟩ := window_round large h g (pack_width ((W_pos d).trans_le large) b)
    ((grid_kernel g h hq big u a _ _).mp e)
  have qc (i : ℕ) : (lifts ℝ Q).coeff i = (Q.coeff i : ℝ) := lift_coeff _ Q i
  let c (i : ℕ) := z i - Q.coeff i
  refine ⟨c,fun i hi => ?_,toR_inj ?_⟩
  · have ac := approx i hi
    rw [pack_coeff b hi,qc] at ac
    have boundR : |(c i : ℝ)| ≤ (bound d w : ℝ) := by
      have eq : (c i : ℝ) = ((z i : ℝ) - f i - (Q.coeff i : ℝ)) + f i := by
        unfold c
        push_cast
        ring
      rw [eq]
      apply (abs_add _ _).trans
      apply (add_le_add ac (hf i hi)).trans
      unfold bound
      push_cast
      exact le_of_eq (by ring)
    exact_mod_cast boundR
  · have cast := Polynomial.map_dvd (algebraMap ℤ ℝ) dv
    have hl : (lifts ℝ Q).natDegree < w := by rw [lift_degree]; exact deg
    have ev := (grid_kernel g h hq big u a w (lifts ℝ Q).coeff).mpr
      (by rw [pack_back hl]; exact cast)
    simp only [qc,realCol] at ev
    simp only [toR_sum,toR_smul,toR_sub,c,Int.cast_sub,sub_smul,sum_sub_distrib,ev,sub_zero]
    exact ez

end
end SignReserve
