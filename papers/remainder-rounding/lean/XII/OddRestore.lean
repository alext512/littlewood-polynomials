import XII.Seed
import XII.Move

/-! Restore grade by reducing the even displacement only. Keep simultaneous control of all rows. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d a : ℕ} {m : ℕ → ℕ} {B H G : ℤ[X]} {z : ℂ}

theorem Guards.restore (h : Guards n k) (hm : B.Monic) (hd : B ∣ modulus n k)
    (he : (2:ℤ[X]) ∣ G - ones ℤ n) :
    ∃ H, OddWord n k false H ∧ B ∣ H-G := by
  obtain ⟨V,hV⟩ := he
  have hh : (V %ₘ B).natDegree < independent n false :=
    (natDegree_modByMonic_le _ hm).trans_lt
      ((natDegree_le_of_dvd hd h.monic.ne_zero).trans_lt h.mod_short)
  refine ⟨_,shift_odd hh h.even k,?_⟩
  have hu : shift n k false (V %ₘ B) - G = -2 * (V - V %ₘ B) := by
    change ones ℤ n + 2*(V %ₘ B) - G = _
    linear_combination -hV
  rw [hu,modByMonic_eq_sub_mul_div _ hm,sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem odd_difference (hg : H.natDegree < n) (ho : ∀ i < n, Odd (H.coeff i)) :
    (2:ℤ[X]) ∣ H - ones ℤ n := by
  apply binary_dvd
  rw [Polynomial.map_sub,odd_whole hg ho]
  simp only [ones,Polynomial.map_sum,Polynomial.map_pow,map_X,sub_self]

theorem odd_quotient (hm : B.Monic) (ho : (2:ℤ[X]) ∣ H)
    (hd : B ∣ H) : ∃ U : ℤ[X], H = 2*B*U := by
  obtain ⟨W,rfl⟩ := ho
  obtain ⟨U,hu⟩ := monic_dvd_twice hm hd
  exact ⟨U,by rw [hu,mul_assoc]⟩

theorem row_eval (ha : 0 < a) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hh : cyclotomic d ℤ ^ a ∣ H) : aeval z H = 0 :=
  (cyclo_dvd_iff hd hz _).mp ((dvd_pow_self _ ha.ne').trans hh)

theorem row_congr (ha : 0 < a) (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hh : cyclotomic d ℤ ^ a ∣ H-G) : aeval z H = aeval z G := by
  have he := row_eval ha hd hz hh
  rwa [_root_.map_sub,sub_eq_zero] at he

theorem telescope_dvd {R : Type} [CommRing R] {a b c d : R}
    (h : d ∣ a-b) (g : d ∣ b-c) : d ∣ a-c := by
  simpa only [sub_add_sub_cancel] using dvd_add h g

theorem co_update (H : ℤ[X]) (k : ℕ) (m : ℕ → ℕ) (V : ℕ → ℤ[X])
    (hd : d ∈ Icc 1 (4*k)) :
    cyclotomic d ℤ ^ m d ∣
      (H + ∑ j ∈ Icc 1 (4*k), 2*coRows (4*k) m j * V j) -
       (H + 2*coRows (4*k) m d * V d) := by
  rw [← add_sum_erase _ _ hd,← add_assoc,add_sub_cancel_left]
  refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (other_rows hd (mem_erase.mp hj).1.symm m) _) _

theorem combine_even (H : ℤ[X]) (k : ℕ) (m : ℕ → ℕ) (V : ℕ → ℤ[X])
    (he : (2:ℤ[X]) ∣ H - ones ℤ n) :
    (2:ℤ[X]) ∣ (H + ∑ j ∈ Icc 1 (4*k), 2*coRows (4*k) m j * V j) - ones ℤ n := by
  rw [add_sub_right_comm]
  exact dvd_add he (Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

end
end XII
