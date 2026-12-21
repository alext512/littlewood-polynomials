import Arithmetic.Amplitude
import Obstruction.Residues

/-! Exact class-sum obstruction of §26. Use the verified cyclic
quotient and signed fiber inequalities from the pinned Paper III. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

variable {n k p : ℕ} {u z : Obstruction.Word}

theorem grouped_congruence (hp : p.Prime) (hk : p ≤ k) (ho : Obstruction.Order n u k) :
    ∃ B : ℤ[X], X^p-1 ∣ Obstruction.polynomial p (Obstruction.signed p n u) -
      C (p:ℤ) * ((X-1)^(k-p+1) * B) := by
  have := hp.pos
  have he : Obstruction.Order n u ((p-1)*1 + (k-p+1)) := ho.weaken (by omega)
  obtain ⟨B,hB⟩ := he.cyclic (s := 1) (r := k-p+1) hp (by omega)
  have hg := Obstruction.grouped hp.pos n u
  refine ⟨B,?_⟩
  simpa only [Obstruction.D,Obstruction.period,pow_one,sub_sub_sub_cancel_left] using dvd_sub hB hg

theorem grouped_data (hp : p.Prime) (hp' : Odd p) (hk : p ≤ k)
    (hu : Obstruction.Signs n u) (ho : Obstruction.Order n u k) :
    ∃ z, Obstruction.Reads p n 1 u z ∧ Obstruction.Allowed p n 1 (min (k-p+1) p) z := by
  have := hp.pos
  exact Obstruction.necessary hp hp' (by omega) (by omega) hu (ho.weaken (by omega))

theorem grouped_order (hp : p.Prime) (hp' : Odd p) (hk : p ≤ k)
    (hu : Obstruction.Signs n u) (ho : Obstruction.Order n u k) :
    ∃ z, (∀ i < p, Obstruction.signed p n u i = (p:ℤ)*z i) ∧
      (X-1)^(min (k-p+1) p) ∣ (Obstruction.polynomial p z).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨z,hr,ha⟩ := grouped_data hp hp' hk hu ho
  refine ⟨z,fun i hi => by simpa only [pow_one] using hr i hi,?_⟩
  change _ ∣ (wordPoly ℤ p z).map (Int.castRingHom (ZMod p))
  rw [word_map,binomial_iff]
  intro j hj
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (ha.vanish j hj)
  simpa only [Obstruction.column,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.coe_castRingHom]
    using hv

theorem class_multiple (hp : p.Prime) (hp' : Odd p) (hk : p ≤ k)
    (hu : Obstruction.Signs n u) (ho : Obstruction.Order n u k) :
    ∀ i < p, (p:ℤ) ∣ Obstruction.signed p n u i := by
  obtain ⟨z,hz,_⟩ := grouped_order hp hp' hk hu ho
  exact fun i hi => ⟨_,hz i hi⟩

end
end Arithmetic.Examples
