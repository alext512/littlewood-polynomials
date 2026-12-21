import Arithmetic.Budget
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval

/-! A collision among binary polynomials gives an annihilator whose
coefficients are bounded by one. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m D d : ℕ} {S : ℤ[X]}

def indicator {D : ℕ} (f : Bits D) (j : ℕ) : ℤ :=
  if h : j < D then if f ⟨j,h⟩ then 1 else 0 else 0

def binary {D : ℕ} (f : Bits D) := wordPoly ℤ D (indicator f)

theorem indicator_values (f : Bits D) (i : ℕ) : indicator f i = 0 ∨ indicator f i = 1 := by
  unfold indicator
  split_ifs <;> simp

theorem binary_coeff (f : Bits D) (i : ℕ) : (binary f).coeff i = indicator f i := by
  by_cases h : i < D
  · exact word_coeff _ h
  by_cases he : D = 0
  · simp [binary,wordPoly,he,indicator]
  rw [binary,coeff_eq_zero_of_natDegree_lt ((word_degree _ _).trans_lt (by omega))]
  simp [indicator,h]

theorem binary_inj : Function.Injective (binary (D := D)) := by
  intro f g h
  funext i
  have he := congrArg (fun Q : ℤ[X] => Q.coeff i) h
  simp only [binary_coeff,indicator,dif_pos i.isLt,Fin.eta] at he
  cases h1 : f i <;> cases h2 : g i <;> simp_all

def radius (D d : ℕ) : ℤ := D * (1 + 2*(D:ℤ))^d

theorem binary_bound (hs : S.Monic) (hu : UnitRoots (S.map toC))
    (f : Bits D) (i : ℕ) : |(binary f %ₘ S).coeff i| ≤ radius D S.natDegree := by
  rw [binary,coeff_mod_word]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ range D, |indicator f j * coord S j i| ≤ (1+2*(D:ℤ))^S.natDegree := by
    intro j hj
    have hc := Fourier.coord_int hs hu (mem_range.mp hj).le i
    rcases indicator_values f j with h|h
    · rw [h,zero_mul,abs_zero]; positivity
    · rwa [h,one_mul]
  simpa only [radius,card_range,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

theorem radius_card (D d : ℕ) :
    (Icc (-(radius D d)) (radius D d)).card ≤ Fourier.modulus D d := by
  have h : 0 ≤ radius D d := by unfold radius; positivity
  have he := Int.card_Icc_of_le (a := -(radius D d)) (b := radius D d) (by linarith)
  apply (Nat.cast_le (α := ℤ)).mp
  rw [he,radius,Fourier.modulus]
  push_cast
  rw [pow_succ']
  linarith [one_le_pow₀ (n := d) (by linarith : 1 ≤ 1 + 2*(D:ℤ))]

theorem collision (hs : S.Monic) (hu : UnitRoots (S.map toC))
    (hc : Fourier.modulus D S.natDegree ^ S.natDegree < 2 ^ D) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ S ∣ Q ∧ ∀ i, |Q.coeff i| ≤ 1 := by
  let d := S.natDegree
  let I := Icc (-(radius D d)) (radius D d)
  let code : Bits D → Fin d → ↥I := fun f i =>
    ⟨(binary f %ₘ S).coeff i,mem_Icc.mpr (abs_le.mp (binary_bound hs hu f i))⟩
  have h : Fintype.card (Fin d → ↥I) < Fintype.card (Bits D) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool]
    exact (Nat.pow_le_pow_left (radius_card D d) d).trans_lt hc
  obtain ⟨f,g,hfg,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt code h
  refine ⟨binary f - binary g, sub_ne_zero.mpr (fun e => hfg (binary_inj e)),?_,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le
      ((word_degree _ _).trans (Nat.sub_le _ _)) ((word_degree _ _).trans (Nat.sub_le _ _)))
  · apply rem_ext hs
    exact fun i => congrArg Subtype.val (congrFun heq i)
  · intro j
    rw [coeff_sub,binary_coeff,binary_coeff]
    rcases indicator_values f j with h|h <;> rcases indicator_values g j with h'|h' <;>
      rw [h,h'] <;> norm_num

def depth (m : ℕ) := m^40

theorem collision_room (hm : 64 ≤ m) (hd : d ≤ m^14) :
    Fourier.modulus (depth m) d ^ d < 2 ^ depth m := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have he : 1 + 2 * depth m ≤ (2^m)^41 := by
    have hh := Nat.lt_pow_self (n := m) (by decide : 1 < 2)
    calc _
        ≤ 3 * m^40 := by
          have : 0 < m^40 := by positivity
          unfold depth
          omega
      _ ≤ m * m^40 := Nat.mul_le_mul_right _ (by omega)
      _ = m^41 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hh.le _
  have hx : 41 * ((d+1)*d) ≤ m^30 := by
    have h1 : d+1 ≤ m^15 := Nat.succ_le_of_lt (hd.trans_lt
      (Nat.pow_lt_pow_right hm1 (by decide)))
    calc _
        ≤ m * (m^15 * m^14) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul h1 hd)
      _ = _ := by ring
  unfold Fourier.modulus
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left he ((d+1)*d)).trans_lt ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  refine (Nat.mul_le_mul_left m hx).trans_lt ?_
  rw [show m*m^30=m^31 by ring]
  exact Nat.pow_lt_pow_right hm1 (by decide)

end
end Arithmetic
