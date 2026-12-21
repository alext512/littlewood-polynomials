import Sw.FiberAt

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

theorem synthesize (hp : Nat.Prime p) (e : m=p^j) (ha : a < p*m) (y : ℕ → ℂ) :
    project p m y a =
      (∑ z ∈ primitiveRoots (p*m) ℂ, readAt (p*m) y z * conj (z^a)) / (p*m:ℕ) := by
  let d := p*m
  have pd : 0 < d := Nat.zero_lt_of_lt ha
  haveI : NeZero d := ⟨pd.ne'⟩
  let ζ := Complex.exp (2*Real.pi*Complex.I/d)
  have z : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d pd.ne'
  have hm : 0 < m := by rw [e]; exact pow_pos hp.pos _
  have gr : d=p^(j+1) := by rw [pow_succ',←e]
  apply (eq_div_iff (show ((p*m:ℕ):ℂ) ≠ 0 by exact_mod_cast (Nat.zero_lt_of_lt ha).ne')).mpr
  rw [mul_comm,← inverse_sum z ha]
  calc
    _ = ∑ i ∈ unitsBelow d, readAt d (project p m y) (ζ^i)*conj ((ζ^i)^a) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi nei
      have g : ¬Nat.Coprime d i := fun k => nei (mem_filter.mpr ⟨hi,k⟩)
      rw [gr,Nat.coprime_pow_left_iff (Nat.succ_pos j),hp.coprime_iff_not_dvd,not_not] at g
      have v : (ζ^i)^m=1 := by
        rw [←pow_mul,z.pow_eq_one_iff_dvd]
        exact Nat.mul_dvd_mul g (dvd_refl m)
      have t := rejects hp.pos v y
      change readAt (p*m) (project p m y) (ζ^i) * _ = 0
      rw [t,zero_mul]
    _ = _ := by
      apply sum_bij (fun i _ => ζ^i)
      · intro i hi
        exact (mem_primitiveRoots pd).mpr (z.pow_of_coprime _ (mem_filter.mp hi).2.symm)
      · exact fun _ h _ k eq => z.pow_inj (mem_range.mp (mem_filter.mp h).1)
          (mem_range.mp (mem_filter.mp k).1) eq
      · intro w hw
        obtain ⟨i,hi,c,h⟩ := z.isPrimitiveRoot_iff.mp ((mem_primitiveRoots pd).mp hw)
        exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,c.symm⟩,h⟩
      · intro i hi
        exact congrArg (· * conj ((ζ^i)^a))
          (keeps hp hm (z.pow_of_coprime _ (mem_filter.mp hi).2.symm) y)

end Fibers

end
end Shortest.Frequency
