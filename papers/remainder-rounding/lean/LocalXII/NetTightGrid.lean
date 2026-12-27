import LocalXII.NetTight
import SignReserve.Grid
import SignReserve.Scale

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
def allow (d : ℕ) := 2*d^2+2*d

theorem tight_total (d : ℕ) (hq : 0 < q) : loss d (grain d) + allow d ≤ C0 d q := by
  have m : N d ≤ M d q := (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_succ _)
  have e : loss d (grain d) ≤ N d := by
    unfold loss grain N
    calc
      _ ≤ (2*(d+1))*((d+1)^2) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = 2*(d+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (Nat.succ_pos d) (by decide : 3 ≤ 6))
  unfold allow C0
  omega

theorem tight_grid {w : ℕ} (large : W d ≤ w) (g : GcdOf L d G) (h : Signed L d) (hq : q.Prime)
    (big : d < q) (u a : ℕ) (x : ZV G.natDegree)
    (integer : ∃ z : ℕ → ℤ, ∑ i ∈ range w, z i • column G (grid q u a i) = x)
    (small : ∃ f : ℕ → ℝ, (∀ i < w, |f i| ≤ (allow d : ℝ)) ∧
        ∑ i ∈ range w, f i • realCol (column G) (grid q u a i) = toR x) :
    ∃ c : ℕ → ℤ, (∀ i < w, |c i| ≤ (C0 d q : ℤ)) ∧
        ∑ i ∈ range w, c i • column G (grid q u a i) = x := by
  obtain ⟨z,hz⟩ := integer
  obtain ⟨f,hf,ef⟩ := small
  have ez := congrArg toR hz
  simp only [toR_sum,toR_smul] at ez
  let b (i : ℕ) := (z i : ℝ) - f i
  have e : ∑ i ∈ range w, b i • realCol (column G) (grid q u a i) = 0 := by
    simp only [b,sub_smul,sum_sub_distrib,ef]
    exact sub_eq_zero.mpr ez
  obtain ⟨Q,dv,deg,approx⟩ := tight_window large h g (pack_width ((W_pos d).trans_le large) b)
    ((grid_kernel g h hq big u a _ _).mp e)
  have qc (i : ℕ) : (SignReserve.lifts ℝ Q).coeff i = (Q.coeff i : ℝ) := lift_coeff _ Q i
  let c (i : ℕ) := z i - Q.coeff i
  refine ⟨c,fun i hi => ?_,toR_inj ?_⟩
  · have ac := approx i hi
    rw [pack_coeff b hi,qc] at ac
    have boundR : |(c i : ℝ)| ≤ (C0 d q : ℝ) := by
      have eq : (c i : ℝ) = ((z i : ℝ) - f i - (Q.coeff i : ℝ)) + f i := by
        unfold c
        push_cast
        ring
      rw [eq]
      apply (abs_add _ _).trans
      apply (add_le_add ac (hf i hi)).trans
      rw [← Nat.cast_add]
      exact_mod_cast tight_total d hq.pos
    exact_mod_cast boundR
  · have cast := Polynomial.map_dvd (algebraMap ℤ ℝ) dv
    have hl : (SignReserve.lifts ℝ Q).natDegree < w := by rw [lift_degree]; exact deg
    have ev := (grid_kernel g h hq big u a w (SignReserve.lifts ℝ Q).coeff).mpr
      (by rw [pack_back hl]; exact cast)
    simp only [qc,realCol] at ev
    simp only [toR_sum,toR_smul,toR_sub,c,Int.cast_sub,sub_smul,sum_sub_distrib,ev,sub_zero]
    exact ez

end Sampling

end
end LocalXII
