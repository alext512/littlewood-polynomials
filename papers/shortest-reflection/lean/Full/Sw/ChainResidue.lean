import Sw.ChainEight

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Factors
open Symmetry

variable {m d n k p i j : ℕ} {ζ : ℂ} {A B F G : ℤ[X]}

theorem at_one_dvd (hp : Nat.Prime p) (e : d=p^(j+1)) :
    LocalDiv d (X-1) F ↔ (p:ℤ) ∣ F.eval 1 := by
  have eq : (phi d).eval 1 = (p:ℤ) := by
    rw [e,toll_eq (one_lt_pow₀ hp.one_lt (by omega)),toll_prime hp]
  constructor
  · rintro ⟨A,B,h⟩
    refine ⟨B.eval 1,?_⟩
    have z := congrArg (eval (1:ℤ)) h
    simpa only [eval_sub,eval_X,eval_one,eval_mul,eq,sub_self,zero_mul,sub_zero] using z
  rintro ⟨z,h⟩
  have a : X-1 ∣ F-phi d*C z := by
    rw [← C_1 (R:=ℤ),dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eq,eval_C,h,sub_self]
  obtain ⟨A,hA⟩ := a
  exact ⟨A,C z,by rw [←hA,sub_sub_cancel]⟩

theorem uniform_dvd (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) :
    uniform ζ ∣ atRoot ζ F ↔ (p:ℤ) ∣ F.eval 1 := by
  have pd : 0 < d := by rw [e]; exact pow_pos hp.pos _
  have s := signed_base d
  rw [uniform,divides_iff pd prim,←at_one_dvd hp e]
  exact ⟨fun h => s.1.trans h,fun h => s.2.trans h⟩

def represent (ζ : ℂ) (z : ringAt ζ) := Classical.choose (atRoot_surjective ζ z)

theorem represents (ζ : ℂ) (z : ringAt ζ) : atRoot ζ (represent ζ z) = z :=
  Classical.choose_spec (atRoot_surjective ζ z)

def residue (p : ℕ) {ζ : ℂ} (z : ringAt ζ) : ZMod p := ((represent ζ z).eval 1:ℤ)

theorem residue_at (hp : Nat.Prime p) (e : d=p^(j+1)) (prim : IsPrimitiveRoot ζ d) (F : ℤ[X]) :
    residue p (atRoot ζ F) = (F.eval 1:ℤ) := by
  have a := (uniform_dvd (F:=represent ζ (atRoot ζ F)-F) hp e prim).mp
    (by rw [map_sub,represents,sub_self]; exact dvd_zero _)
  rw [eval_sub] at a
  rw [residue,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact a

end Factors

end
end Shortest.Frequency
