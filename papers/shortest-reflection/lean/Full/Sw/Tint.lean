import Sw.AllEntries

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r : ℕ} {F G : ℤ[X]} {y : Word}

def tint (y : Word) : ℤ[X] →+ ℤ[X] where
  toFun F := F.sum fun j c => monomial j (y j*c)
  map_zero' := by simp
  map_add' F G := sum_add_index F G (fun j c => monomial j (y j*c))
    (by simp) (by simp [mul_add])

theorem tint_one (y : Word) (i : ℕ) (c : ℤ) :
    tint y (monomial i c) = monomial i (y i*c) :=
  sum_monomial_index c (fun j a => monomial j (y j*a)) (by simp)

theorem tint_coeff (y : Word) (F : ℤ[X]) (i : ℕ) :
    (tint y F).coeff i = y i*F.coeff i := by
  induction F using Polynomial.induction_on' with
  | add G H a b => rw [map_add,coeff_add,coeff_add,a,b,mul_add]
  | monomial j c =>
    rw [tint_one,coeff_monomial,coeff_monomial]
    split <;> simp_all

theorem tint_len (y : Word) (F : ℤ[X]) : (tint y F).natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [tint_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem tint_X (y : Word) (F : ℤ[X]) (i : ℕ) :
    tint y (X^i*F) = X^i*tint (fun j => y (j+i)) F := by
  ext j
  rw [tint_coeff,coeff_X_pow_mul',coeff_X_pow_mul',tint_coeff]
  split
  next h => rw [Nat.sub_add_cancel h]
  next => rw [mul_zero]

theorem tint_times (y : Word) (F : ℤ[X]) (c : ℤ) :
    tint y (C c*F) = C c*tint y F := by
  ext i
  rw [tint_coeff,coeff_C_mul,coeff_C_mul,tint_coeff]
  ring

def Wraps (d : ℕ) (y : Word) := ∀ j, y (j+d) = y j

theorem Wraps.times (h : Wraps d y) (i j : ℕ) : y (j+d*i)=y j := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem Wraps.modulo (h : Wraps d y) (i : ℕ) : y (i%d) = y i := by
  have g := h.times (i/d) (i%d)
  rw [Nat.mod_add_div] at g
  exact g.symm

theorem Wraps.geometric (h : Wraps d y) (m : ℕ) (F : ℤ[X]) :
    tint y (layer m d * F) = layer m d * tint y F := by
  rw [layer,sum_mul,map_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [tint_X,show (fun j => y (j+d*i)) = y from funext (h.times i)]

def ZeroSum (p m : ℕ) (y : Word) := ∀ j, ∑ i ∈ range p, y (j+m*i) = 0

theorem ZeroSum.translate (h : ZeroSum p m y) (k : ℕ) : ZeroSum p m (fun j => y (j+k)) := by
  intro j
  simpa only [add_right_comm _ k] using h (j+k)

theorem ZeroSum.annuls (h : ZeroSum p m y) (F : ℤ[X]) :
    ∑ i ∈ range p, tint (fun j => y (j+m*i)) F = 0 := by
  ext j
  rw [finset_sum_coeff]
  simp only [tint_coeff,←sum_mul,h j,zero_mul,coeff_zero]

theorem ZeroSum.divides (h : ZeroSum p m y) (dv : layer p m ^ a ∣ F) :
    (X^m-1)^a ∣ tint y F := by
  induction a generalizing F y with
  | zero => simp
  | succ a ih =>
    rw [pow_succ'] at dv
    obtain ⟨G,rfl⟩ := dv
    rw [mul_assoc,layer,sum_mul,map_sum,←layer,pow_succ']
    rw [←sub_zero (∑ i ∈ range p, tint y (X^(m*i)*(layer p m ^ a*G))),
        ←h.annuls (layer p m ^ a*G),←sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [tint_X,←sub_one_mul]
    apply mul_dvd_mul
    · rw [pow_mul]
      simpa using sub_dvd_pow_sub_pow (X^m : ℤ[X]) 1 i
    · exact ih (h.translate _) (dvd_mul_right _ _)

end
end Shortest.Frequency
