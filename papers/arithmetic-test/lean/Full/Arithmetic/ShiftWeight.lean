import Arithmetic.ShiftSupport

/-! Move a slowly varying weight past every averaging shift, with the
distance bound independent of the number of terms in the convolution. -/
namespace Arithmetic.ContinuousTime
open Finset
noncomputable section

def Sup (v : Residues.Seq ℝ) (B : ℝ) := ∀ j, |v j| ≤ B
def Change (W : ℤ → ℝ) (H : ℝ) :=
  ∀ j k : ℤ, |W j - W k| ≤ H * |(j:ℝ) - k|
def Difference (v u : Residues.Seq ℝ) (W : ℤ → ℝ) (E : ℝ) :=
  ∀ j, |u j - v j * W j| ≤ E

variable {J m : ℕ} {ms : List ℕ} {u v l : Residues.Seq ℝ}
  {B E H : ℝ} {W : ℤ → ℝ}

theorem mean_bound (hm : 0 < m) (f : ℕ → ℝ) (h : ∀ i < m, |f i| ≤ B) :
    |(∑ i ∈ range m, f i) / m| ≤ B := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B
    (fun i hi => h i (mem_range.mp hi))).trans_eq (by rw [card_range,nsmul_eq_mul,mul_comm]))

theorem Sup.average (hv : Sup v B) (J : ℕ) (hm : 0 < m) :
    Sup (Residues.average J m v) B := by
  intro j
  rw [Residues.average_value]
  exact mean_bound hm _ fun _ _ => hv _

theorem Sup.chain (hv : Sup v B) (J : ℕ) (hp : Residues.Positive ms) :
    Sup (Residues.chain J ms v) B := by
  induction ms generalizing v with
  | nil => exact hv
  | cons m ms ih =>
    rw [Residues.chain]
    exact ih (hv.average J (hp _ List.mem_cons_self)) (fun d hd => hp d (List.mem_cons_of_mem _ hd))

theorem Sup.modulate (hv : Sup v 1) (hw : ∀ j, |W j| ≤ B) :
    Sup (Residues.modulate v W) B := by
  intro j
  rw [Residues.modulate_value,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv j)).trans (hw j)

theorem Difference.average (he : Difference v u W E) (hv : Sup v 1)
    (hw : Change W H) (hh : 0 ≤ H) (J : ℕ) (hm : 0 < m) :
    Difference (Residues.average J m v) (Residues.average J m u) W (E+H*(m*J)) := by
  intro j
  rw [Residues.average_value,Residues.average_value,div_mul_eq_mul_div,← sub_div,
    sum_mul,← sum_sub_distrib]
  apply mean_bound hm
  intro d hd
  let k := j - (d:ℤ)*J
  have hc : |W k - W j| ≤ H*(m*J) := by
    refine (hw k j).trans (mul_le_mul_of_nonneg_left ?_ hh)
    dsimp [k]
    push_cast
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right J hd.le
  change |u k - v k * W j| ≤ _
  rw [show u k - v k * W j = (u k - v k * W k) + v k * (W k - W j) by ring]
  refine (abs_add_le _ _).trans (add_le_add (he k) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv k)).trans hc

theorem Difference.chain (he : Difference v u W E) (hv : Sup v 1)
    (hw : Change W H) (hh : 0 ≤ H) (J : ℕ) (hp : Residues.Positive ms) :
    Difference (Residues.chain J ms v) (Residues.chain J ms u) W (E+H*(ms.sum*J)) := by
  induction ms generalizing v u E with
  | nil => simpa [Residues.chain] using he
  | cons m ms ih =>
    have hm := hp m List.mem_cons_self
    rw [Residues.chain,Residues.chain,List.sum_cons,Nat.cast_add,add_mul,mul_add,← add_assoc]
    exact ih (he.average hv hw hh J hm) (hv.average J hm)
      (fun d hd => hp d (List.mem_cons_of_mem _ hd))

theorem weighted_chain (hv : Sup v 1) (hw : Change W H) (hh : 0 ≤ H)
    (J : ℕ) (hp : Residues.Positive ms) :
    Difference (Residues.chain J ms v) (Residues.chain J ms (Residues.modulate v W))
      W (H*(ms.sum*J)) := by
  have he : Difference v (Residues.modulate v W) W 0 := by
    intro j
    simp [Residues.modulate_value]
  simpa only [zero_add] using he.chain hv hw hh J hp

theorem slack_sup {ρ : ℝ} (hr : 0 ≤ ρ) (hs : Residues.Slack ρ v l) :
    Sup v 1 ∧ Sup l 1 := by
  constructor
  · intro j
    exact (hs j).2.1.trans (sub_le_self _ hr)
  · intro j
    rw [abs_of_nonneg (hs j).1]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hs j).2.2

variable {R : Finset ℕ} {S : ℝ} {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ}

theorem ratio_le (pr : ∀ p ∈ R, 0 < p) (b : Residues.Budget R g A S) (hs : 0 < S)
    (j : ℤ) : |Residues.corrections R g j / S| ≤ 1/2 := by
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_div,inv_mul_eq_div]
  exact Residues.corrections_bound pr b j

theorem Sup.output (hv : Sup v B) (hl : Sup l B) (J : ℕ)
    (hp : Residues.Positive ms) (pr : ∀ p ∈ R, 0 < p) (b : Residues.Budget R g A S)
    (hs : 0 < S) : Sup (Residues.output J ms R g S v l) (2*B) := by
  intro j
  rw [Residues.output,Finsupp.add_apply,Residues.modulate_value,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (hv.chain J hp j) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((ratio_le pr b hs j).trans (by norm_num))).trans
    (hl.chain J hp j)

theorem weighted_output (hv : Sup v 1) (hl : Sup l 1) (hw : Change W H) (hh : 0 ≤ H)
    (J : ℕ) (hp : Residues.Positive ms) (pr : ∀ p ∈ R, 0 < p)
    (b : Residues.Budget R g A S) (hs : 0 < S) :
    Difference (Residues.output J ms R g S v l)
      (Residues.output J ms R g S (Residues.modulate v W) (Residues.modulate l W))
      W (2*(H*(ms.sum*J))) := by
  intro j
  rw [Residues.output,Residues.output,Finsupp.add_apply,Finsupp.add_apply,
    Residues.modulate_value,Residues.modulate_value,add_mul,add_sub_add_comm,
    mul_right_comm (Residues.chain J ms l j),← sub_mul,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (weighted_chain hv hw hh J hp j) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((ratio_le pr b hs j).trans (by norm_num))).trans
    (weighted_chain hl hw hh J hp j)

end
end Arithmetic.ContinuousTime
