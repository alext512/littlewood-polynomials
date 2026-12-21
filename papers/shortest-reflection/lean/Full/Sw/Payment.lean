import Sw.Root
import Sw.Tower

/-! Integral divisibility at a primitive frequency. Only the multipliers are
natural numbers. Both the correcting polynomial and the quotient are integral. -/
namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

abbrev phi (d : ℕ) := cyclotomic d ℤ

def Pays (d : ℕ) (F : ℤ[X]) (k : ℕ) := ∃ T, phi d ∣ C (k:ℤ) - F*T

variable {d e a b k : ℕ} {F G : ℤ[X]} {z : ℂ}

theorem point (hd : 0 < d) (hz : IsPrimitiveRoot z d) :
    phi d ∣ F ↔ aeval z F = (0:ℂ) := by
  rw [phi,cyclotomic_eq_minpoly hz hd]
  refine ⟨?_,minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd)⟩
  rintro ⟨R,rfl⟩
  rw [map_mul,minpoly.aeval,zero_mul]

theorem Pays.one (d : ℕ) : Pays d 1 1 := ⟨1,by simp⟩

theorem Pays.weaken (h : Pays d G a) (f : F ∣ G) : Pays d F a := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨P,rfl⟩ := f
  exact ⟨P*T,by rwa [← mul_assoc]⟩

theorem Pays.mul (h : Pays d F a) (h' : Pays d G b) : Pays d (F*G) (a*b) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨R,hr⟩ := h'
  refine ⟨T*R,?_⟩
  rw [Nat.cast_mul,map_mul]
  convert dvd_add (dvd_mul_of_dvd_left ht (C (b:ℤ))) (dvd_mul_of_dvd_left hr (F*T)) using 1
  ring

theorem Pays.pow (h : Pays d F a) (b : ℕ) : Pays d (F^b) (a^b) := by
  induction b with
  | zero => simp [Pays.one]
  | succ b ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Pays.multi {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]} {m : ι → ℕ}
    (h : ∀ i ∈ s, Pays d (f i) (m i)) : Pays d (∏ i ∈ s, f i) (∏ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pays.one]
  | @insert x s hn ih =>
    rw [prod_insert hn,prod_insert hn]
    exact (h x (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Pays.combine (h : Pays d F a) (h' : Pays d F b) (co : Nat.Coprime a b) :
    Pays d F 1 := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨R,hr⟩ := h'
  refine ⟨C (Nat.gcdA a b) * T + C (Nat.gcdB a b) * R,?_⟩
  rw [← show (a:ℤ)*Nat.gcdA a b + b*Nat.gcdB a b = ((1:ℕ):ℤ) from
        (Nat.gcd_eq_gcd_ab a b).symm.trans (congrArg (Nat.cast : ℕ → ℤ) co),
    map_add,map_mul,map_mul]
  convert dvd_add (dvd_mul_of_dvd_left ht (C (Nat.gcdA a b)))
    (dvd_mul_of_dvd_left hr (C (Nat.gcdB a b))) using 1
  ring

end
end Shortest.Frequency
