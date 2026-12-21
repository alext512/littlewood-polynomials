import Sw.Probes
import Sw.Flip

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {m n k i : ℕ} {s : Frame} {v : Tag}

theorem generous (a : v ∈ s.tests) : idx v * s.count v ≤ 4*s.U := by
  have pm := (Frame.member.mp a).1
  have hd : idx v ≤ 2*(idx v).totient := by
    unfold idx
    rw [Nat.totient_prime_pow pm (Nat.succ_pos v.2),Nat.succ_sub_one,pow_succ,
        mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by have := pm.two_le; omega)
  calc
    _ ≤ 2*(idx v).totient * s.count v := Nat.mul_le_mul_right _ hd
    _ ≤ 4*s.U := by rw [mul_assoc]; have := Frame.margin a; omega

theorem standard (l : 0 < m) (t : k+4*s.U^2 ≤ 2^55) :
    Nonempty (Filter m (2^55) (s.complete k)) := by
  have a : Filter m 1 (X-1) := by simpa using simple (by decide : 0 < 1) l
  obtain ⟨av⟩ := a.power k
  have q : ∀ v ∈ s.tests, Nonempty (Filter m (4*s.U) (factor v ^ s.count v)) := by
    intro v hv
    have e := (simple (idx_pos hv) l).change
      (cyclotomic.dvd_X_pow_sub_one (idx v) ℤ) le_rfl
    obtain ⟨f⟩ := e.power (s.count v)
    exact ⟨f.change (dvd_refl _) (generous hv)⟩
  obtain ⟨g⟩ := collect s.tests _ q
  refine ⟨(av.product g).change (dvd_refl _) (le_trans ?_ t)⟩
  rw [one_mul]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ s.card).trans (le_of_eq (by ring))) _

/-- A short polynomial with an arbitrarily high central coefficient relative
to every other coefficient, clearing the required cyclotomic factors. -/
theorem column (size : 2^115 ≤ n) (t : k+4*s.U^2 ≤ 2^55) :
    ∃ F : ℤ[X], s.complete k ∣ F ∧ 2 * F.natDegree < n ∧ 0 < F.coeff 0 ∧
      ∀ j, 0 < j → (n:ℤ)*|F.coeff j| ≤ 2^120 * F.coeff 0 := by
  let m := (n-1)/2^56
  have p : 0 < m := by unfold m; omega
  have w : n ≤ 2^57*m := by unfold m; omega
  obtain ⟨f⟩ := standard p t
  refine ⟨f.kernel,f.clears,?_,(f.centre size w (by decide : 0 < 1)).1,
    fun j hj => (f.centre size w hj).2⟩
  have := f.cost
  unfold m at this
  omega

theorem invert (s : Frame) (k : ℕ) : s.complete k ∣ (s.complete k).reverse := by
  rw [Frame.complete,Frame.cycle,reverse_mul_of_domain,flip_first,flip_all,mul_assoc]
  exact dvd_mul_left _ _

end Smooth

end
end Shortest.Frequency
