import Biased.Criterion
import Mathlib.Algebra.BigOperators.Fin

/-! A deterministic first sign converts an arbitrary odd lift into the
zero target used in Paper III. Its variance is zero, so the energy test
on all other sites is unchanged. -/
namespace Arithmetic.Fourier
open Finset Biased
noncomputable section

variable {m k L : ℕ} {A : Table m k} {H : Fin m → ℤ} {w : Bias m}
variable {δ : ℝ}

def target (A : Table m k) (H : Fin m → ℤ) (t : Fin k) := ∑ j, H j * A j t
def augment (A : Table m k) (H : Fin m → ℤ) : Table (m+1) k :=
  Fin.cons (fun t => -target A H t) A

def fixed (w : Bias m) : Bias (m+1) := Fin.cons 1 w
def rnd (A : Table m k) (a : Mode k L) (j : Fin m) : ℤ := -⌊phaseRow A a j + 1/2⌋
def row (A : Table m k) (a : Mode k L) : Bias m := Biased.residual A (rnd A) a

def Hit (A : Table m k) (H : Fin m → ℤ) (f : Sample m) :=
  ∀ t, output A f t = target A H t
def hits (A : Table m k) (H : Fin m → ℤ) : Finset (Sample m) := by
  classical
  exact univ.filter (Hit A H)

theorem mem_hits {f : Sample m} : f ∈ hits A H ↔ Hit A H f := by
  classical
  simp [hits]

theorem row_bound (A : Table m k) (a : Mode k L) (j : Fin m) :
    |row A a j| ≤ 1/2 := by
  have p := Int.floor_le (phaseRow A a j + 1/2)
  have q := Int.lt_floor_add_one (phaseRow A a j + 1/2)
  rw [row,Biased.residual,rnd,Int.cast_neg]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem phase_succ (a : Mode k L) (j : Fin m) :
    phaseRow (augment A H) a j.succ = phaseRow A a j := by
  simp [phaseRow,augment]

theorem row_succ (a : Mode k L) (j : Fin m) :
    row (augment A H) a j.succ = row A a j := by
  simp only [row,Biased.residual,rnd,phase_succ]

theorem energy_fixed (a : Mode k L) :
    energy (fixed w) (row (augment A H) a) = energy w (row A a) := by
  rw [energy,Fin.sum_univ_succ]
  simp only [fixed,Fin.cons_zero,Fin.cons_succ,row_succ,variance,one_pow,
    sub_self,zero_mul,zero_add,energy]

theorem cubic_fixed (a : Mode k L) :
    cubic (fixed w) (row (augment A H) a) = cubic w (row A a) := by
  rw [cubic,Fin.sum_univ_succ]
  simp only [fixed,Fin.cons_zero,Fin.cons_succ,row_succ,variance,one_pow,
    sub_self,zero_mul,zero_add,cubic]

theorem phase_zero (A : Table m k) (H : Fin m → ℤ) (a : Mode k L) :
    phaseRow (augment A H) a 0 = -∑ j, (H j:ℝ) * phaseRow A a j := by
  simp only [phaseRow,augment,Fin.cons_zero,target,Int.cast_neg,Int.cast_sum,
    Int.cast_mul,mul_neg,sum_neg_distrib,mul_sum,neg_inj]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

theorem matched_phase (hodd : ∀ i, Odd (H i)) (a : Mode k L)
    (hmatch : ∑ j, w j * row A a j = ∑ j, (H j:ℝ) * row A a j) :
    ∃ z : ℤ, (∑ j, fixed w j * row (augment A H) a j) -
       ∑ j, (rnd (augment A H) a j : ℝ) = 2 * z := by
  choose v hv using hodd
  refine ⟨∑ j, v j * rnd A a j,?_⟩
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [fixed,Fin.cons_zero,Fin.cons_succ,row_succ,one_mul,hmatch]
  simp only [row,Biased.residual,phase_zero,rnd,phase_succ]
  push_cast
  simp only [show ∀ j, (H j:ℝ) = 2 * (v j:ℝ) + 1 from fun j => by exact_mod_cast hv j]
  simp only [mul_add,add_mul,mul_assoc,sum_add_distrib,one_mul,← mul_sum]
  ring

theorem bounded_fixed (h : bounded w) : bounded (fixed w) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [fixed]
  · simpa only [fixed,Fin.cons_succ] using h i

theorem lengths (hl : ∀ t, |target A H t| + ∑ j, |A j t| < (L:ℤ)) :
    budget (augment A H) L := by
  intro t
  rw [Fin.sum_univ_succ]
  simpa [augment] using hl t

theorem weights (b : Bool) (f : Sample m) :
    weight (fixed w) (Fin.cons b f) = tilt 1 b * weight w f := by
  simp [weight,Fin.prod_univ_succ,fixed]

theorem hit_iff (f : Sample m) :
    ZeroEvent (augment A H) (Fin.cons true f) ↔ Hit A H f := by
  unfold ZeroEvent Hit
  apply forall_congr'
  intro t
  rw [output,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,augment,sign,ite_true,one_mul,neg_add_eq_zero]
  exact eq_comm

theorem prob_fixed (A : Table m k) (w : Bias m) (H : Fin m → ℤ) :
    probability (augment A H) (fixed w) = ∑ f ∈ hits A H, weight w f := by
  classical
  let e : Bool × Sample m ≃ Sample (m+1) := Fin.consEquiv (fun _ => Bool)
  rw [probability,← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool,hits,sum_filter]
  change (∑ f : Sample m, if ZeroEvent (augment A H) (Fin.cons true f) then
      weight (fixed w) (Fin.cons true f) else 0) +
    (∑ f : Sample m, if ZeroEvent (augment A H) (Fin.cons false f) then
      weight (fixed w) (Fin.cons false f) else 0) = _
  have ht : tilt 1 true = 1 := by norm_num [tilt,sign]
  have hf : tilt 1 false = 0 := by norm_num [tilt,sign]
  simp only [weights,ht,hf,zero_mul,one_mul,ite_self,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro f _
  simp only [hit_iff]

end
end Arithmetic.Fourier
