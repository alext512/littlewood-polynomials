import LocalXII.TerseD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

def Binary (P V : ℤ[X]) := Short P V ∧ ∀ i, V.coeff i = 0 ∨ V.coeff i = 1

def debt (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) (V : ℤ[X]) :=
  (T-lifted n mode V)%ₘ P

def Solve (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) (V : ℤ[X]) :=
  Binary P V ∧ (4:ℤ[X]) ∣ debt P T n mode V

theorem pack_zeros (f : ℕ → ℤ) (h : ∀ i ≥ d, f i = 0) (i : ℕ) :
    (pack d f).coeff i = f i := by
  by_cases hi : i < d
  · exact pack_coeff _ hi
  rw [h _ (le_of_not_gt hi)]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [pack]
  exact coeff_eq_zero_of_natDegree_lt ((pack_width hd f).trans_le (le_of_not_gt hi))

theorem split_parity (h : Short P Q) :
    ∃ V U : ℤ[X], Binary P V ∧ Short P U ∧ Q = V + 2*U := by
  let V := pack P.natDegree fun i => Q.coeff i % 2
  let U := pack P.natDegree fun i => Q.coeff i / 2
  have v (i : ℕ) : V.coeff i = Q.coeff i % 2 :=
    pack_zeros _ (fun j hj => by rw [h j hj]; rfl) i
  have u (i : ℕ) : U.coeff i = Q.coeff i / 2 :=
    pack_zeros _ (fun j hj => by rw [h j hj]; rfl) i
  refine ⟨V,U,⟨fun i hi => by rw [v,h i hi]; rfl,fun i => by rw [v]; omega⟩,
    fun i hi => by rw [u,h i hi]; rfl,?_⟩
  ext i
  rw [two_mul,coeff_add,coeff_add,v,u]
  omega

theorem debt_eq (hp : P.Monic) (H V : ℤ[X]) (mode : Option ℤ) (n : ℕ) :
    debt P (H%ₘ P) n mode V = (H-lifted n mode V)%ₘ P :=
  modByMonic_eq_of_dvd_sub hp (by rw [sub_sub_sub_cancel_right]; exact residue hp _)

theorem lift_sum (n : ℕ) (mode : Option ℤ) (V U : ℤ[X]) :
    lifted n mode (V+U) = lifted n mode V + 2*mix n U mode := by
  rw [lifted,lifted,mul_add,mix_add,mix_two n U,add_assoc]

theorem exists_binary (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) :
    ∃ V, Solve P (H%ₘ P) n mode V := by
  obtain ⟨Q,hq,h⟩ := early hn fr hp recip
  obtain ⟨V,U,hv,_,rfl⟩ := split_parity hq
  refine ⟨V,hv,?_⟩
  rw [debt_eq hp]
  rw [lift_sum,mix_two] at h
  have e : (H-lifted n mode V)%ₘ P = (2 * (2*mix n U mode))%ₘ P := by
    refine modByMonic_eq_of_dvd_sub hp ?_
    have t := dvd_neg.mpr h
    convert t using 1
    ring
  rw [e,rem_add hp,rem_add hp]
  exact ⟨mix n U mode %ₘ P,by ring⟩

end Input

end
end LocalXII
