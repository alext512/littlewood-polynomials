import SignReserve.Theorem

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n : ℕ} {L G : ℤ[X]} {K : Type} [Field K] [CharZero K]

theorem same_power (h : Signed L d) (g : GcdOf L d G) {i j : ℕ}
    (eq : column G i = column G j) : G ∣ (X^i-X^j : ℤ[X]) := by
  have neq : G ≠ 1 := by
    have := (g.rank h).1
    rintro rfl
    simp at this
  rw [← modByMonic_eq_zero_iff_dvd g.monic,sub_modByMonic,sub_eq_zero]
  ext k
  by_cases hk : k < G.natDegree
  · exact congrFun eq ⟨k,hk⟩
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ g.monic neq).trans_le
    (not_lt.mp hk)),coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ g.monic neq).trans_le
    (not_lt.mp hk))]

theorem high_power (h : Signed L d) (g : GcdOf L d G) {z : K}
    (hz : 1 < (lifts K G).rootMultiplicity z) {i j : ℕ} (lt : i < j) :
    column G j ≠ column G i := by
  intro eq
  have nz : (lifts K G).coeff 0 ≠ 0 := by
    rw [lift_coeff]
    exact_mod_cast g.nz h
  have z0 : z ≠ 0 := by
    intro e
    subst z
    apply nz
    rw [coeff_zero_eq_eval_zero]
    exact (rootMultiplicity_pos (lifts_ne K g.monic.ne_zero)).mp (by omega)
  have dv := Polynomial.map_dvd (algebraMap ℤ K) (same_power h g eq)
  have ge : 0 < j-i := by omega
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,
      show (X^j-X^i : K[X]) = X^i * (X^(j-i)-1) by
        rw [mul_sub,← pow_add,Nat.add_sub_cancel' lt.le,mul_one]] at dv
  have dv' := (drop_shift nz i).mp dv
  have root := rootMultiplicity_pos (lifts_ne K g.monic.ne_zero) |>.mp
    (show 0 < (lifts K G).rootMultiplicity z by omega)
  have one : z^(j-i) = 1 := by
    apply sub_eq_zero.mp
    have hit := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr root).trans dv')
    simpa [IsRoot] using hit
  have vc := simple_power z0 ge
  rw [one,map_sub,expand_X,expand_C,map_one] at vc
  have nn : (X^(j-i)-1 : K[X]) ≠ 0 := by
    intro no
    rw [no,rootMultiplicity_zero] at vc
    contradiction
  exact (not_le.mpr hz) ((mult_of_dvd nn dv' z).trans vc.le)

/-- Part C §5 uses only the target list 2V_j, not the full class of residuals. -/
theorem reserve_bound (h : Signed L d) (g : GcdOf L d G) {z : K}
    (hz : 1 < (lifts K G).rootMultiplicity z) (S : Finset ℕ)
    (all : ∀ i < n, SignedOn (column G) S ((2:ℤ) • column G i)) :
    Nat.clog 2 n ≤ S.card := by
  classical
  choose f bits exacts using fun i : Fin n => all i.val i.isLt
  let code := fun i : Fin n => fun j : ↥S => decide (f i j = 1)
  have inj : Function.Injective code := by
    intro i j eq
    have val : (2:ℤ) • column G i.val = (2:ℤ) • column G j.val := by
      rw [← exacts i, ← exacts j]
      apply sum_congr rfl
      intro k hk
      have test := congrFun eq (⟨k,hk⟩ : ↥S)
      simp only [code,decide_eq_decide] at test
      have bi := bits i k hk
      have bj := bits j k hk
      unfold Bit at bi bj
      rw [show f i k = f j k by omega]
    have same : column G i.val = column G j.val := by
      ext k
      have y := congrFun val k
      simp only [Pi.smul_apply,smul_eq_mul] at y
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l | l | l
    · exact (high_power h g hz l same.symm).elim
    · exact l
    · exact (high_power h g hz l same).elim
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

end
end LocalXII
