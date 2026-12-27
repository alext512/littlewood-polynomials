import LocalXII.NetDual

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {z w : ℂ}
open Arithmetic
def piece (c : Coeffs G) (z : ℂ) : ℂ[X] :=
  if hz : z ∈ roster G then ∑ i : Fin (times G z), C (c ⟨z,hz⟩ i) * X^i.val else 0

theorem piece_order (c : Coeffs G) (hz : z ∈ roster G) :
    (piece c z).degree < (times G z : WithBot ℕ) := by
  rw [piece,dif_pos hz]
  apply degree_sum_le _ _ |>.trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (times G z))).mpr
  intro i _
  exact (degree_C_mul_X_pow_le i.val _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

theorem description (g : GcdOf L d G) (h : Signed L d)
    (f : ℂ[X] →ₗ[ℂ] ℂ) (kill : ∀ p, SignReserve.lifts ℂ G ∣ p → f p = 0) :
    ∃ c : Coeffs G, ∀ j, f (X^j) = signal (roster G) (piece c) j := by
  obtain ⟨c,hc⟩ := expand_form g h f kill
  refine ⟨c,fun j => ?_⟩
  rw [hc,signal,fixed,← sum_attach (roster G)]
  apply sum_congr rfl
  intro z _
  rw [piece,dif_pos z.property,eval_finset_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [pair,drive_Xpow,zero_add,Arithmetic.oscillation,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem piece_degree (g : GcdOf L d G) (h : Signed L d) (c : Coeffs G)
    (z : ℂ) (hz : z ∈ roster G) : (piece c z).natDegree < d := by
  by_cases hn : piece c z = 0
  · rw [hn,natDegree_zero]
    exact (g.rank h).1.trans_le (g.rank h).2
  have hlt : (piece c z).degree < (d : WithBot ℕ) :=
    (piece_order c hz).trans_le (WithBot.coe_le_coe.mpr ((times_size G z).trans (g.rank h).2))
  rw [Polynomial.degree_eq_natDegree hn] at hlt
  exact WithBot.coe_lt_coe.mp hlt

end Sampling

end
end LocalXII
