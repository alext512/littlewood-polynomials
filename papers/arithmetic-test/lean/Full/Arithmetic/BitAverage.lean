import Arithmetic.Fourier

/-! Half the difference of two odd sites is integral. Fourier inversion
in these coordinates costs exactly Q^r modes, with no bound on the lift. -/
namespace Arithmetic.LocalFourier
open Finset Biased Real
noncomputable section

variable {n r Q : ℕ} {A : Biased.Table n r} {H : Fin n → ℤ} {w : Bias n}

def gapSite (x : ℤ) (b : Bool) : ℤ := (Biased.sign b - x) / 2

def gap (A : Biased.Table n r) (H : Fin n → ℤ) (s : Sample n) (t : Fin r) : ℤ :=
  ∑ j, gapSite (H j) (s j) * A j t

theorem twice_site {x : ℤ} (hx : Odd x) (b : Bool) :
    2 * gapSite x b = Biased.sign b - x := by
  obtain ⟨y,hy⟩ := hx
  cases b <;> simp [gapSite,Biased.sign] <;> omega

theorem twice_gap (hodd : ∀ j, Odd (H j)) (s : Sample n) (t : Fin r) :
    2 * gap A H s t = output A s t - Fourier.target A H t := by
  simp only [gap,mul_sum,← mul_assoc,twice_site (hodd _),sub_mul,sum_sub_distrib,
    output,Fourier.target]

theorem gap_iff (hodd : ∀ j, Odd (H j)) (s : Sample n) :
    (∀ t, gap A H s t = 0) ↔ Fourier.Hit A H s := by
  unfold Fourier.Hit
  apply forall_congr'
  intro t
  have := twice_gap (A := A) hodd s t
  omega

def Matches (A : Biased.Table n r) (H : Fin n → ℤ) (w : Bias n) : Prop :=
  ∀ t, (Fourier.target A H t:ℝ) = ∑ j, w j * (A j t:ℝ)

theorem gap_bound (hl : budget A Q) (hodd : ∀ j, Odd (H j)) (hw : bounded w)
    (hm : Matches A H w) (s : Sample n) (t : Fin r) : |gap A H s t| < (Q:ℤ) := by
  have h : ∀ t, 2 * ∑ j, |A j t| < ((2 * Q:ℕ):ℤ) := by
    intro i
    push_cast
    linarith [hl i]
  have g := Fourier.target_budget hm hw h t
  push_cast at g
  have e : |output A s t| ≤ ∑ j, |A j t| := by
    unfold output
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    cases s j <;> simp [sign]
  have hs := abs_sub (output A s t) (Fourier.target A H t)
  rw [← twice_gap hodd,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at hs
  omega

theorem select (hq : 0 < Q) (hl : budget A Q) (hodd : ∀ j, Odd (H j))
    (hw : bounded w) (hm : Matches A H w) (s : Sample n) :
    ∑ a : Mode r Q, character (gap A H s) a =
      if s ∈ Fourier.hits A H then (Q:ℂ)^r else 0 := by
  classical
  unfold character
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Fin Q)
    (fun t a => char1 Q (gap A H s t) a)]
  simp only [one_column hq (gap_bound hl hodd hw hm s _),Fourier.mem_hits,
    ← gap_iff hodd]
  split
  · rename_i e
    simp [e]
  · rename_i e
    push_neg at e
    obtain ⟨t,ht⟩ := e
    exact prod_eq_zero (mem_univ t) (if_neg ht)

def angle (A : Biased.Table n r) (a : Mode r Q) (j : Fin n) :=
  (1 / (Q:ℝ)) * ∑ t, (a t).val * (A j t:ℝ)

def adjust (A : Biased.Table n r) (a : Mode r Q) (j : Fin n) : ℤ :=
  -⌊angle A a j + 1/2⌋

def u (A : Biased.Table n r) (a : Mode r Q) : Bias n :=
  fun j => angle A a j + (adjust A a j:ℝ)

theorem half_open (a : Mode r Q) (j : Fin n) :
    -(1/2:ℝ) ≤ u A a j ∧ u A a j < 1/2 := by
  have p := Int.floor_le (angle A a j + 1/2)
  have q := Int.lt_floor_add_one (angle A a j + 1/2)
  rw [u,adjust,Int.cast_neg]
  constructor <;> linarith

theorem u_bound (a : Mode r Q) (j : Fin n) : |u A a j| ≤ 1/2 :=
  abs_le.mpr ⟨(half_open a j).1,(half_open a j).2.le⟩

def bitFactor (x : ℤ) (w p : ℝ) : ℂ :=
  ∑ b : Bool, (tilt w b:ℂ) * cis ((gapSite x b:ℝ) * (2 * π * p))

def terms (A : Biased.Table n r) (H : Fin n → ℤ) (w : Bias n) (a : Mode r Q) :=
  ∏ j, bitFactor (H j) (w j) (angle A a j)

theorem site_formula {x : ℤ} (hx : Odd x) (w p : ℝ) :
    bitFactor x w p = cis (-(π*x*p)) * Biased.factor w (π*p) := by
  rw [bitFactor,Biased.factor,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm (cis _),← cis_add]
  have h : 2 * (gapSite x b:ℝ) = Biased.sign b - (x:ℝ) := by
    exact_mod_cast twice_site hx b
  rw [show (gapSite x b:ℝ) * (2 * π * p) =
    -(π*x*p) + (Biased.sign b:ℝ) * (π*p) by
      linear_combination π * p * h]

theorem exchange (A : Biased.Table n r) (H : Fin n → ℤ) (s : Sample n) (a : Mode r Q) :
    ∏ j, cis ((gapSite (H j) (s j):ℝ) * (2 * π * angle A a j)) =
      character (gap A H s) a := by
  unfold character char1
  rw [← cis_sum,← cis_sum]
  congr 1
  simp only [angle,step,gap,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  ring

theorem expectation (A : Biased.Table n r) (H : Fin n → ℤ) (w : Bias n) (a : Mode r Q) :
    terms A H w a = ∑ s : Sample n, (weight w s : ℂ) * character (gap A H s) a := by
  unfold terms bitFactor
  rw [← independent w (fun j b => cis ((gapSite (H j) b:ℝ) * (2 * π * angle A a j)))]
  exact sum_congr rfl fun s _ => by rw [exchange]

theorem bit_inversion (hq : 0 < Q) (hl : budget A Q) (hodd : ∀ j, Odd (H j))
    (hw : bounded w) (hm : Matches A H w) :
    ∑ a : Mode r Q, terms A H w a = (↑(∑ s ∈ Fourier.hits A H, weight w s):ℂ) * Q^r := by
  simp only [expectation]
  rw [sum_comm,Complex.ofReal_sum,sum_mul,← univ_inter (Fourier.hits A H),
    ← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,select hq hl hodd hw hm s]
  split <;> simp

theorem origin_term (hq : 0 < Q) (hodd : ∀ j, Odd (H j)) :
    terms A H w (origin r hq) = 1 := by
  simp [terms,origin,angle,site_formula (hodd _),at_zero]

theorem real_inversion (hq : 0 < Q) (hl : budget A Q) (hodd : ∀ j, Odd (H j))
    (hw : bounded w) (hm : Matches A H w) :
    ∑ a : Mode r Q, (terms A H w a).re =
      (∑ s ∈ Fourier.hits A H, weight w s) * Q^r := by
  have t := congrArg Complex.re (bit_inversion hq hl hodd hw hm)
  rw [Complex.re_sum] at t
  exact t.trans (by norm_cast)

end
end Arithmetic.LocalFourier
