import Sw.NeighborResults

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

open Real

theorem upper_79 (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (nd : 5703028 ≤ lg n) (dv : q ∣ 31^4)
    (r : Restriction (2^88) k q n 2851000 μ)
    (hd : d ∈ band (2^88)) (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    v μ d ≤ (1028812880431*log p+310*33000000)/1970000 := by
  unfold v
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have kp : (k:ℝ) ≤ 1028812880431 := by exact_mod_cast hi
  rcases Nat.eq_zero_or_pos (μ d) with z|live
  · rw [z,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨b,e⟩ := mem_band.mp hd
  have z := orders_mem.mpr (show 0 < d ∧ d ≤ 2^88 by omega)
  rcases lt_or_ge (base k q d) (μ d) with ex|ex
  · have t := largeSetting lo hi nd dv
    have a := (largeCap lo hi nd dv r).1
    have pay := (spent t r z ex).trans (outer_bill a t.money hd hp eq)
    have dt := Nat.totient_pos.mpr (show 0 < d by omega)
    rw [le_div_iff₀ (by positivity),lg_bin,lg,←mul_div_assoc,le_div_iff₀ log2pos] at pay
    push_cast at pay
    have le : p ≤ d := by rw [eq]; exact Nat.le_self_pow (by omega) _
    have maxlog := upper_log (le.trans e)
    push_cast at maxlog
    linarith only [maxlog,LogTest.precise_two.2,pay,mul_le_mul_of_nonneg_left LogTest.precise_two.1.le
      (by positivity : 0 ≤ (d.totient:ℝ) * μ d),show 0 ≤ (d.totient:ℝ)*μ d by positivity,
      mul_le_mul_of_nonneg_right kp lp.le,lp]
  rw [base,if_neg b.ne'] at ex
  split at ex
  next h =>
    have w : p ∣ d := by rw [eq,pow_succ]; exact dvd_mul_left _ _
    have c := hp.dvd_of_dvd_pow (w.trans (h.trans dv))
    have p31 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp c
    have de := Nat.le_of_dvd (by decide : 0 < 31^4) (h.trans dv)
    have m : (d.totient:ℝ)*μ d ≤ 923521 := by
      exact_mod_cast (show d.totient*μ d ≤ 923521 from (Nat.mul_le_mul
        ((Nat.totient_le d).trans de) ex).trans (by decide))
    rw [p31]
    have l := (LogTest.integer (d:=31) (j:=4) (by decide) (by decide)).natural
      (l:=3) (u:=4) (by decide +kernel) (by decide +kernel)
    simp only [Nat.cast_ofNat] at l ⊢
    linarith only [l.1,m]
  omega


theorem paper_79_80 (g : Grid (2^88) k q n 2851000 a μ)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (len : 2^5703028 ≤ n)
    (dv : q ∣ 31^4) (hd : d ∈ band (2^88)) (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    v μ d ≤ (1028812880431*log p+310*33000000)/1970000 ∧ v μ d ≤ 530000*log p := by
  have nd : 5703028 ≤ lg n := by simpa only [Nat.cast_ofNat] using binary_min len
  exact ⟨upper_79 lo hi nd dv g.rule hd hp eq,Short.paper_80 lo hi nd dv g.rule hd hp eq⟩

end Neighbor

end
end Shortest.Frequency
