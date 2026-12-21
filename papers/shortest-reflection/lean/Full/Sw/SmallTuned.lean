import Sw.SmallHigh
import Sw.SmallReduced

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]} {Z : ℤ[X]} {c t : ℤ}

theorem adjusted (hcaps : 2*s.cap ≤ s.U) (l : |4*t*c-T.eval 1| ≤ 8*c)
    (bnd : ∀ i, (D:ℤ)*|Z.coeff i| ≤ c*R)
    (hc : 0 < c) (u : D*8*(2^r*2^expense s) ≤ d^r*b) (i : ℕ) :
    (D:ℤ)*|(Shortest.Frequency.adjust s r d Z T c t).coeff i| ≤ (c*(d:ℤ)^r)*↑(R+b:ℕ) := by
  rw [Shortest.Frequency.adjust,coeff_add,coeff_C_mul,coeff_C_mul,Nat.cast_add]
  have x : (D:ℤ)*8*(2^r*2^expense s) ≤ (d:ℤ)^r*b := by exact_mod_cast u
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg D : (0:ℤ) ≤ D)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℤ)^r)]
  have g := mul_le_mul l (smooth_saving s r d hcaps i) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg D : (0:ℤ) ≤ D),
    mul_le_mul_of_nonneg_left (bnd i) (by positivity : (0:ℤ) ≤ (d:ℤ)^r),
    mul_le_mul_of_nonneg_left x hc.le]

theorem tune_low (hcaps : 2*s.cap ≤ s.U) (a : Matched s r n D R S) (h : Admitted s n r S)
    (p : 0 < D) (q : 0 < d) (w : r*d+2*s.U^2 < n)
    (pay : D*8*(2^r*2^expense s) ≤ d^r*b)
    (fee : (↑(R+b:ℕ):ℝ)/D ≤ 9995/10000) :
    ∃ B w, Ready s r n S B w ∧ C (4:ℤ) ∣ B - a.A := by
  obtain ⟨T,e⟩ := a.agrees
  have g : (X-1)^r ∣ a.A := (dvd_mul_right _ _).trans a.initial
  obtain ⟨t,le,lo,hi⟩ := vary_exact g s T a.positive
  have l : r+2*s.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  refine ⟨_,_,⟨a.odd.vary s r t,vary_len a.lenA l _,lo,hi,?_,
    tune_identity e a.lenA a.lenZ w a.positive q t,?_⟩,vary_clear ..⟩
  · rw [vary,←sub_sub]
    exact dvd_sub (a.full h) (dvd_mul_of_dvd_left (s.complete_dvd h.pos) _)
  intro i
  have pc := a.positive
  have z : (0:ℝ) < ↑(a.cost*(d:ℤ)^r) := by positivity
  apply le_trans _ fee
  rw [abs_div,abs_of_pos z,div_le_div_iff₀ z (by positivity),mul_comm _ (D:ℝ),
    mul_comm (↑(R+b:ℕ):ℝ)]
  exact_mod_cast adjusted hcaps le a.flat pc pay i


theorem tuned (lo : 24000 ≤ r) (hi : r ≤ H) (a : Matched frame3 r small denom maxFee main) :
    ∃ B w, Ready frame3 r small main B w ∧ C (4:ℤ) ∣ B - a.A := by
  apply tune_low (b:=reserved) (by decide) a (admitted (by omega) hi)
    (by decide) (by positivity : 0 < 2^4096)
    (stride_space (hi.trans (by decide)) (by decide) (large_enough (by decide)))
    _ (by norm_num [maxFee,reserved,denom])
  apply (Nat.mul_le_mul_right _ (by decide : denom*8 ≤ 2^53)).trans
  rw [←pow_add,←pow_add,←pow_mul]
  have z : 53+(r+expense frame3) ≤ 4096*r := by
    change 53+(r+18*((18+2)*2^18)) ≤ 4096*r
    omega
  exact (Nat.pow_le_pow_right (by decide) z).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem middle (lo : 24000 ≤ r) (hi : r ≤ H) : Reflection.Supplied small r := by
  obtain ⟨a,p⟩ := matched
  obtain ⟨c,e⟩ := at_lower a hi
  obtain ⟨B,w,t,h⟩ := tuned lo hi c
  apply supply t _ (by omega) hi
  intro odd
  exact (paired_lower (e.symm ▸ p) odd).change h

end Little

end
end Shortest.Frequency
