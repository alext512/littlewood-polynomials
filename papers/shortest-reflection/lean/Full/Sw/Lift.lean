import Sw.Half

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d n k b : ℕ} {P Q F G H : ℤ[X]}

theorem LocalDiv.odd_cancel (odd : Odd b) (pay : Pays d P b)
    (h : LocalDiv d P (C (2:ℤ)*F)) : LocalDiv d P F := by
  obtain ⟨z,e⟩ := odd
  have t := (show LocalDiv d P (C (b:ℤ)) from pay).right (dvd_mul_right _ F)
  have f := h.right (dvd_mul_right _ (C (z:ℤ)))
  convert t.sub f using 1
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,map_add,map_mul,map_one]
  ring

theorem LocalDiv.correct (odd : Odd b) (pay : Pays d P b)
    (main : LocalDiv d P Q) (w : C (2:ℤ) ∣ P*G - H)
    (target : ∃ Z, phi d ∣ Q-H-C (2:ℤ)*Z) :
    ∃ Z, phi d ∣ Q-P*(G+C (2:ℤ)*Z) := by
  obtain ⟨Z,h⟩ := target
  obtain ⟨R,r⟩ := w
  have t : LocalDiv d P (C (2:ℤ)*(Z-R)) := by
    have u := (main.sub (LocalDiv.of_dvd d (dvd_mul_right P G))).sub (LocalDiv.vanish h)
    convert u using 1
    rw [mul_sub,← r]
    ring
  obtain ⟨B,hB⟩ := LocalDiv.odd_cancel odd pay t
  refine ⟨B,?_⟩
  convert dvd_add h (dvd_mul_of_dvd_right hB (C (2:ℤ))) using 1
  rw [mul_sub,mul_sub,←r]
  ring

theorem reduce_one (F : ℤ[X]) (hd : 0 < d) :
    ∃ Z, Z.natDegree < d.totient ∧ phi d ∣ F-Z := by
  have h : (phi d).Monic := cyclotomic.monic _ _
  have g : (phi d).natDegree = d.totient := natDegree_cyclotomic d ℤ
  have ne : phi d ≠ 1 := by
    intro e
    rw [e,natDegree_one] at g
    exact (Nat.totient_pos.mpr hd).ne g
  refine ⟨F %ₘ phi d,by rw [←g]; exact natDegree_modByMonic_lt _ h ne,?_⟩
  exact ⟨_,sub_eq_iff_eq_add'.mpr (modByMonic_add_div F h).symm⟩

theorem fix_parity (pm : P.Monic) (h : reduce 2 P ∣ reduce 2 H) :
    C (2:ℤ) ∣ P*(H /ₘ P)-H := by
  apply (red_zero 2 _).mp
  rw [map_sub,sub_eq_zero,map_mul]
  have e : reduce 2 (H /ₘ P) = reduce 2 H /ₘ reduce 2 P :=
    map_divByMonic _ pm
  rw [e]
  obtain ⟨R,f⟩ := h
  have m : (reduce 2 P).Monic := pm.map (Int.castRingHom (ZMod 2))
  rw [f,mul_divByMonic_cancel_left R m]

theorem layer_width (hn : 0 < n) : (layer n 1).natDegree < n := by
  unfold layer
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_)
    (show n-1 < n by omega)
  intro i hi
  rw [natDegree_X_pow,one_mul]
  have := mem_range.mp hi
  omega

end
end Shortest.Frequency
