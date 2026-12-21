import Arithmetic.Projection

/-! Products of averaging and difference operators act both on polynomial
coefficients and on sequences. Track support length and absolute loss. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

structure Controlled (P : ℂ[X]) (d : ℕ) (B : ℝ) : Prop where
  degree : P.natDegree ≤ d
  nonneg : 0 ≤ B
  coeff : ∀ (Q : ℂ[X]) (c : ℝ), CoeffBound Q c → CoeffBound (P*Q) (B*c)
  action : ∀ (u : ℕ → ℂ) (i : ℕ) (c : ℝ), (∀ j ≤ d, ‖u (i+j)‖ ≤ c) →
    ‖drive P u i‖ ≤ B*c

variable {P Q : ℂ[X]} {d e : ℕ} {a b : ℝ}

theorem Controlled.mono (h : Controlled P d a) (hd : d ≤ e) (ha : a ≤ b) :
    Controlled P e b := by
  refine ⟨h.degree.trans hd,h.nonneg.trans ha,?_,?_⟩
  · intro R c hc
    exact (h.coeff R c hc).mono (mul_le_mul_of_nonneg_right ha hc.nonneg)
  · intro u i c hc
    have hc' : 0 ≤ c := (norm_nonneg _).trans (hc 0 (Nat.zero_le _))
    exact (h.action u i c (fun j hj => hc j (hj.trans hd))).trans
      (mul_le_mul_of_nonneg_right ha hc')

theorem Controlled.mul (h : Controlled P d a) (g : Controlled Q e b) :
    Controlled (P*Q) (d+e) (a*b) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree),
    mul_nonneg h.nonneg g.nonneg,?_,?_⟩
  · intro R c hc
    rw [mul_assoc,mul_assoc]
    exact h.coeff _ _ (g.coeff R c hc)
  · intro u i c hc
    rw [drive_mul,mul_assoc]
    apply h.action
    intro j hj
    exact g.action _ _ _ (fun k hk => by rw [add_assoc]; exact hc _ (Nat.add_le_add hj hk))

theorem Controlled.sub (h : Controlled P d a) (g : Controlled Q d b) :
    Controlled (P-Q) d (a+b) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.degree g.degree),
    add_nonneg h.nonneg g.nonneg,?_,?_⟩
  · intro R c hc
    rw [sub_mul,add_mul]
    exact (h.coeff R c hc).sub (g.coeff R c hc)
  · intro u i c hc
    rw [drive_sub,Pi.sub_apply,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.action u i c hc) (g.action u i c hc))

theorem Controlled.constant (z : ℂ) : Controlled (C z) 0 ‖z‖ := by
  refine ⟨by simp,norm_nonneg _,fun _ _ h => h.scale z,?_⟩
  intro u i c hc
  rw [drive_C,norm_mul]
  exact mul_le_mul_of_nonneg_left (hc 0 le_rfl) (norm_nonneg _)

theorem Controlled.one : Controlled 1 0 1 := by simpa using constant 1

theorem Controlled.shift (d : ℕ) : Controlled (X^d) d 1 := by
  refine ⟨by simp,zero_le_one,?_,?_⟩
  · intro R c hc
    rw [one_mul]
    exact hc.shift d
  · intro u i c hc
    rw [drive_Xpow,one_mul]
    exact hc d le_rfl

theorem Controlled.pow (h : Controlled P d a) (k : ℕ) :
    Controlled (P^k) (k*d) (a^k) := by
  induction k with
  | zero => rw [pow_zero,zero_mul,pow_zero]; exact .one
  | succ k ih => rw [pow_succ,Nat.succ_mul,pow_succ]; exact ih.mul h

theorem Controlled.sum {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (ha : 0 ≤ a)
    (h : ∀ i ∈ s, Controlled (f i) d a) :
    Controlled (∑ i ∈ s, f i) d (s.card * a) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).degree),
    by positivity,?_,?_⟩
  · intro R c hc
    rw [sum_mul,mul_assoc]
    exact CoeffBound.sum _ _ (fun i hi => (h i hi).coeff R c hc)
  · intro u j c hc
    rw [drive_sum,mul_assoc]
    apply (norm_sum_le _ _).trans
    exact le_trans (sum_le_card_nsmul _ _ (a*c) (fun i hi => (h i hi).action u j c hc)) (by simp)

theorem Controlled.prod {ι : Type} (s : Finset ι) (f : ι → ℂ[X])
    (h : ∀ i ∈ s, Controlled (f i) d 1) : Controlled (∏ i ∈ s, f i) (s.card*d) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,zero_mul]; exact .one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_not_mem hi,add_mul,one_mul,add_comm]
    simpa only [one_mul] using (h i (mem_insert_self _ _)).mul
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem controlled_diff {z : ℂ} (hz : ‖z‖ = 1) (d : ℕ) : Controlled (X^d-C z) d 2 := by
  have hc := (Controlled.constant z).mono (Nat.zero_le d) hz.le
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact (Controlled.shift d).sub hc

end
end Arithmetic
