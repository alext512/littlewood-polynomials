import Arithmetic.BitAverage
import Arithmetic.SharpCone

/-! Separate the close and remote ranges. The split uses half the paper's A
in sign variance units. This stricter cutoff leaves the statement unchanged. -/
namespace Arithmetic.LocalFourier
open Finset Biased Real
noncomputable section

variable {n r Q : ℕ} {A : Biased.Table n r} {H : Fin n → ℤ} {w : Bias n}
variable {B δ : ℝ}

theorem extract (hodd : ∀ j, Odd (H j)) {a : Mode r Q}
    (hmatch : ∑ j, u A a j * (w j - H j) = 0) :
    terms A H w a = ∏ j, centered (w j) (π * u A a j) := by
  have hx := hodd
  choose v hv using hx
  let f (j : Fin n) := π * (u A a j * (w j - H j) + 2 * (v j:ℝ) * adjust A a j)
  have he (j : Fin n) : bitFactor (H j) (w j) (angle A a j) =
      cis (f j) * centered (w j) (π * u A a j) := by
    rw [site_formula (hodd j),take_phase _ _ (adjust A a j),← mul_assoc,← cis_add]
    unfold f u
    rw [show (H j:ℝ) = 2 * (v j:ℝ) + 1 by exact_mod_cast hv j]
    congr 2
    ring
  have t : ∑ j, f j = 2 * π * ((∑ j, v j * adjust A a j:ℤ):ℝ) := by
    unfold f
    rw [← mul_sum,sum_add_distrib,hmatch,zero_add]
    push_cast
    simp only [mul_assoc,← mul_sum]
    ring
  rw [terms,prod_congr rfl (fun j _ => he j),prod_mul_distrib,← cis_sum,t,
    cis_turn,one_mul]

theorem decay (hw : bounded w) (hodd : ∀ j, Odd (H j)) (a : Mode r Q) :
    ‖terms A H w a‖ ≤ exp (-2 * energy w (u A a)) := by
  rw [terms,norm_prod,energy,mul_sum,Real.exp_sum]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  rw [site_formula (hodd j),factor_shift _ _ (adjust A a j),norm_mul,cis_norm,
    one_mul,norm_mul,cis_norm,one_mul]
  exact single_decay (hw j) (u_bound a j)

def CloseRows (Q : ℕ) (B δ : ℝ) (A : Biased.Table n r) (H : Fin n → ℤ) (w : Bias n) : Prop :=
  ∀ a : Mode r Q, ∑ j, u A a j ^ 2 ≤ 2 * B / δ →
    (∀ j, |u A a j| ≤ 1 / (64 * B)) ∧ ∑ j, u A a j * (w j - H j) = 0

theorem lower_mode (hB : 1 ≤ B) (hδ : 0 < δ) (hw : ∀ j, |w j| ≤ 1 - 2*δ)
    (hodd : ∀ j, Odd (H j)) (hc : CloseRows Q B δ A H w) (a : Mode r Q) :
    -exp (-B) ≤ (terms A H w a).re := by
  have hb : bounded w := fun j => (hw j).trans (sub_le_self _ (by positivity))
  rcases le_or_gt (energy w (u A a)) (B/2) with he|he
  · have h := Fourier.square_sum (by positivity : 0 < 2*δ) hw he
    have e : B/2 / (2*δ) ≤ 2 * B / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      nlinarith
    obtain ⟨hs,hm⟩ := hc a (h.trans e)
    rw [extract hodd hm]
    exact (neg_nonpos.mpr (exp_pos _).le).trans (sharp_positive hb hB hs he).le
  · exact (abs_le.mp (((Complex.abs_re_le_norm _).trans (decay hb hodd a)).trans
      (exp_le_exp.mpr (by linarith)))).1

theorem total (hq : 0 < Q) (hB : 1 ≤ B) (hδ : 0 < δ) (hw : ∀ j, |w j| ≤ 1 - 2*δ)
    (hodd : ∀ j, Odd (H j)) (hc : CloseRows Q B δ A H w) :
    1 - (Q:ℝ)^r * exp (-B) ≤ ∑ a : Mode r Q, (terms A H w a).re := by
  classical
  have b (a : Mode r Q) :
      (if a = origin r hq then 1 else 0) - exp (-B) ≤ (terms A H w a).re := by
    split
    · rename_i e
      rw [e,origin_term hq hodd,Complex.one_re]
      exact sub_le_self _ (exp_pos _).le
    · rw [zero_sub]; exact lower_mode hB hδ hw hodd hc a
  have t := sum_le_sum (s := univ) (fun a _ => b a)
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,
    nsmul_eq_mul,count_modes] at t
  exact t

end
end Arithmetic.LocalFourier
