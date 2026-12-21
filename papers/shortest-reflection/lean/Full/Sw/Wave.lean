import Sw.Jump

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Spectrum

variable {d n k : ℕ} {u : Seq ℂ} {z : ℂ} {P Q : ℂ[X]} {S : Submodule ℂ (Seq ℂ)}

def wave (z : ℂ) (b : ℕ) : Seq ℂ := fun i => (i:ℂ)^b * z^i

def step (z : ℂ) : Module.End ℂ (Seq ℂ) := aeval jump (X - C z)

theorem step_apply (z : ℂ) (u : Seq ℂ) (i : ℕ) :
    step z u i = u (i+1) - z * u i := by
  rw [step,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Pi.sub_apply,Module.algebraMap_end_apply]
  rfl

theorem step_wave (k : ℕ) (z : ℂ) (w : Seq ℂ) (i : ℕ) :
    (step z ^ k) (fun j => w j * z^j) i =
      act (delta 1 ^ k) w i * z^(i+k) := by
  induction k generalizing i with
  | zero => rw [pow_zero,pow_zero,act_one,Module.End.one_apply]; rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,step_apply,ih,ih,act_pow,act_delta]
    rw [Nat.add_right_comm i 1 k,←Nat.add_assoc i k 1,pow_succ]
    ring

theorem difference_high (k i : ℕ) :
    act (delta 1 ^ k) (fun j => (j:ℂ)^k) i = (k.factorial:ℂ) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have e : (fun j : ℕ => (j:ℂ)^(k+1)) = fun j : ℕ => (j:ℂ)*(j:ℂ)^k :=
      funext fun _ => pow_succ' _ _
    rw [e,difference_linear (fun j => (j:ℂ)^k),ih,power_order (Nat.lt_succ_self _),
      Pi.zero_apply,mul_zero,zero_add,Nat.factorial_succ]
    push_cast
    rfl

theorem killed (z : ℂ) {b : ℕ} (hb : b < k) : (step z ^ k) (wave z b) = 0 := by
  funext i
  unfold wave
  rw [step_wave k z (fun j => (j:ℂ)^b),power_order hb,Pi.zero_apply,zero_mul]

theorem leading (z : ℂ) (k : ℕ) (i : ℕ) :
    (step z ^ k) (wave z k) i = (k.factorial:ℂ)*z^k*z^i := by
  unfold wave
  rw [step_wave k z (fun j => (j:ℂ)^k),difference_high,pow_add]
  ring

theorem from_initial (h : step z u = 0) : ∀ i, u i = u 0 * z^i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have e := congrFun h i
    rw [step_apply,Pi.zero_apply,sub_eq_zero,ih] at e
    rw [e,pow_succ]
    ring

theorem belongs (nz : z ≠ 0) (h : (step z ^ k) u = 0) (b : ∀ i < k, wave z i ∈ S) :
    u ∈ S := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at h
    exact h.symm ▸ S.zero_mem
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply] at h
    let x := (step z ^ k) u 0 / ((k.factorial:ℂ) * z^k)
    have nz' : (k.factorial:ℂ) * z^k ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (pow_ne_zero _ nz)
    have a : (step z ^ k) (u - x • wave z k) = 0 := by
      rw [map_sub,map_smul,sub_eq_zero]
      funext i
      rw [from_initial h i,Pi.smul_apply,smul_eq_mul,leading,←mul_assoc]
      exact congrArg (· * z^i) (div_mul_cancel₀ _ nz').symm
    exact (S.sub_mem_iff_left (S.smul_mem x (b k (Nat.lt_succ_self _)))).mp
      (ih a (fun i hi => b i (Nat.lt_succ_of_lt hi)))

theorem resolves_root (nz : z ≠ 0) (b : ∀ i < k, wave z i ∈ S) :
    Resolves S ((X - C z)^k) := by
  intro u h
  rw [map_pow] at h
  exact belongs nz h b

end Spectrum

end
end Shortest.Frequency
