import LocalXII.TraceSum
import SignReserve.Window
import LocalXII.Increment

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

def table (i : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | s+1 => let prior := table i s
           let last := allTrace (s+1) i - ∑ d ∈ (s+1).properDivisors, prior d
           fun d => if d = s+1 then last else prior d

def traceInt (s i : ℕ) := table i s s

theorem table_value (i u : ℕ) : ∀ s, 0 < s → s ≤ u → (table i u s:ℂ) = raw s i := by
  induction u with
  | zero => intro s hs hi; omega
  | succ u ih =>
    intro s hs hi
    rw [table]
    dsimp only
    split
    next e =>
      subst s
      rw [Int.cast_sub,Int.cast_sum,split_trace hs]
      congr 1
      refine sum_congr rfl fun d hd => ih d (Nat.pos_of_mem_properDivisors hd)
        (Nat.le_of_lt_succ (Nat.mem_properDivisors.mp hd).2)
    next => exact ih s hs (by omega)

theorem trace_value (p : 0 < s) (i : ℕ) : (traceInt s i:ℂ) = raw s i :=
  table_value i s _ p le_rfl

theorem trace_size (p : 0 < s) (i : ℕ) : |traceInt s i| ≤ (s:ℤ) := by
  have hh : ‖(traceInt s i : ℂ)‖ ≤ (s:ℝ) := by
    rw [trace_value p,raw]
    refine (norm_sum_le _ _).trans ?_
    have e (z : ℂ) (hz : z ∈ primitiveRoots s ℂ) : ‖z^i‖ = 1 := by
      rw [norm_pow,primitive_norm p ((mem_primitiveRoots p).mp hz),one_pow]
    rw [sum_congr rfl e,sum_const,Complex.card_primitiveRoots,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.totient_le s
  rw [Complex.norm_intCast] at hh
  exact_mod_cast hh

def traces (s i : ℕ) (Q : ℝ[X]) :=
  ∑ t ∈ range s.totient, Q.coeff t * (traceInt s (t+i) : ℝ)

theorem traces_eq (p : 0 < s) (i : ℕ) (Q : ℝ[X]) (low : Q.natDegree < s.totient) :
    (traces s i Q:ℂ) = ∑ z ∈ primitiveRoots s ℂ, eval z (Q.map rC) * z^i := by
  have one (z : ℂ) : eval z (Q.map rC) * z^i =
      ∑ t ∈ range s.totient, (Q.coeff t:ℂ)*z^(t+i) := by
    calc
      _ = eval z ((SignReserve.pack s.totient Q.coeff).map rC) * z^i := by
        rw [SignReserve.pack_back low]
      _ = _ := by
        simp only [SignReserve.pack,Polynomial.map_sum,Polynomial.map_mul,map_C,
          Polynomial.map_pow,map_X,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,
          sum_mul,pow_add,mul_assoc]
        rfl
  rw [sum_congr rfl (fun z _ => one z),sum_comm]
  unfold traces
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,trace_value p,raw,mul_sum]

end Compression

end
end LocalXII
