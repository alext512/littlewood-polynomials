import XII.Abel
import XII.Measure

/-! The exact mean term and a uniform error for every periodic weighted pair of basis rows. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {f : ℕ → ℂ} {n t D i j : ℕ} {V : ℝ} {μ : ℂ}

def moment (n i j : ℕ) (f : ℕ → ℂ) :=
  (∑ x ∈ range n, f x * (factor i j (point n x):ℂ)) / n

def quadError (n t D : ℕ) (V : ℝ) :=
  (4*t+1)*V*quadBound D / n

theorem quadrature (hn : 0 < n) (ht : 0 < t) (hf : Function.Periodic f t)
    (hu : ∀ i, ‖f i‖ ≤ V) (hm : ‖μ‖ ≤ V) (ha : ∑ i ∈ range t, f i = t*μ)
    (hi : i ≤ D) (hj : j ≤ D) :
    ‖moment n i j f - (if i=j then μ else 0)‖ ≤ quadError n t D V := by
  have hv := (norm_nonneg _).trans hm
  let a := fun x => f x - μ
  have hper : Function.Periodic a t := fun x => by dsimp only [a]; rw [hf x]
  have hzero : ∑ x ∈ range t, a x = 0 := by
    rw [show (∑ x ∈ range t, a x) = _ from sum_sub_distrib (f:=f) (g:=fun _ => μ)]
    rw [ha,sum_const,card_range,nsmul_eq_mul,sub_self]
  have hbound (x : ℕ) : ‖a x‖ ≤ 2*V := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu x) hm)
  have he := weighted_sum hn ht hper (by positivity) hbound hzero hi hj
  have h1 : ‖moment n i j a‖ ≤ 2*t*(2*V)*quadBound D/n := by
    rw [moment,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right he (by positivity)
  let y := (∑ x ∈ range n, factor i j (point n x)) / n - (if i=j then 1 else 0)
  have hy : |y| ≤ quadBound D/n := by
    simpa only [add_zero] using diagonal_grid hi hj hn (Nat.zero_le 1)
  have h2 : ‖μ*(y:ℂ)‖ ≤ V*(quadBound D/n) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hm hy (abs_nonneg _) hv
  have eqn : moment n i j f - (if i=j then μ else 0) =
      moment n i j a + μ*(y:ℂ) := by
    simp only [moment,a,y,sub_mul,sum_sub_distrib,← mul_sum,Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite,
      Complex.ofReal_one,Complex.ofReal_zero]
    split <;> ring
  rw [eqn]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [quadError]
  ring

def cross (n i j : ℕ) (z w : ℂ) (a : ℕ → ℂ) :=
  (∑ x ∈ range n, a x * wave n 0 z i x * conj (wave n 0 w j x)) / n

theorem cross_eq (n i j : ℕ) (z w : ℂ) (a : ℕ → ℂ) :
    cross n i j z w a = moment n i j (fun x => a x * (z * conj w)^x) := by
  simp only [cross,moment,wave,add_zero,_root_.map_mul,_root_.map_pow,
    Complex.conj_ofReal,mul_pow,factor,Complex.ofReal_mul]
  congr 1
  apply sum_congr rfl
  intro t _
  ring

theorem initial_wave (n t : ℕ) : wave n 0 1 0 t = 1 := by
  simp [wave,L,normFactor,raw]

theorem single_eq (n i : ℕ) (z : ℂ) (a : ℕ → ℂ) :
    colSum n i a z = cross n i 0 z 1 a := by
  simp only [cross,colSum,initial_wave,map_one,mul_one]

end
end XII.Frame
