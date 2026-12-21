import Sw.PoleFamily

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

def sieve (s : Finset ℕ) (μ : ℕ → ℕ) (d i : ℕ) (z : ℂ) :=
  (X-C z)^i * (removed d z ^ μ d * cast (fieldP (s.erase d) μ))

theorem sieve_identity (hd : d ∈ s) (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (hi : i ≤ μ d) :
    (X-C z)^(μ d-i)*sieve s μ d i z = cast (fieldP s μ) := by
  rw [sieve,←mul_assoc,←pow_add,Nat.sub_add_cancel hi,←mul_assoc,
      ←mul_pow,removed_id pd prim]
  unfold cast
  rw [←Polynomial.map_pow,←Polynomial.map_mul]
  exact congrArg (Polynomial.map (Int.castRingHom ℂ)) (mul_prod_erase _ (fun j => phi j^μ j) hd)

theorem other_root (he : e ∈ s) (pe : 0 < e) (hw : IsPrimitiveRoot w e) :
    (X-C w)^μ e ∣ cast (fieldP s μ) := by
  have g : (X-C w) ∣ cast (phi e) := by
    rw [dvd_iff_isRoot,IsRoot.def,at_cast]
    exact (point pe hw).mp (dvd_refl _)
  rw [cast,fieldP,Polynomial.map_prod]
  refine dvd_trans ?_ (dvd_prod_of_mem (fun j => (phi j^μ j).map (Int.castRingHom ℂ)) he)
  dsimp only
  rw [Polynomial.map_pow]
  exact pow_dvd_pow_of_dvd g _

theorem rejected (hd : d ∈ s) (pd : 0 < d) (prim : IsPrimitiveRoot z d) (hi : i ≤ μ d)
    (he : e ∈ s) (pe : 0 < e) (hw : IsPrimitiveRoot w e) (hj : j < μ e) (ne : w ≠ z) :
    aeval jump (sieve s μ d i z) (wave w j) = 0 := by
  have f := other_root (μ:=μ) he pe hw
  rw [←sieve_identity hd pd prim hi] at f
  have g : IsCoprime ((X-C w)^μ e) ((X-C z)^(μ d-i)) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).pow
  obtain ⟨P,l⟩ := g.dvd_of_dvd_mul_left f
  rw [l,mul_comm,map_mul,Module.End.mul_apply,map_pow,←step,killed w hj,map_zero]

end Poles

end
end Shortest.Frequency
