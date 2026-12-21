import Arithmetic.OrdinaryPeriod
import Arithmetic.ProgressionTest

/-! Equation (34) holds already at the finite cap. No asymptotic
restriction on the block or conditioning assumption is needed. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k h d : ℕ} {a : ℝ} {s : Finset ℕ}

theorem finite_factors (hm : 2 ≤ m) (hk0 : 0 < k) (hk : k ≤ cap m) (ha : Allowed m a) :
    pad m k (retained m k a) = ∏ d ∈ insert 1 (retained m k a),
      cyclotomic d ℤ ^ (nodeCap m k d + 1) := by
  let t := retained m k a
  have hs : ∀ i ∈ t, IsPrimePow i := fun _ hi => powers_primePow hi
  have h1 : 1 ∉ t := fun h => (hs _ h).ne_one rfl
  change pad m k t = ∏ d ∈ insert 1 t, _
  have ho : orderPoly m k = (X-1)^k * ∏ d ∈ t, cyclotomic d ℤ ^ mult m k d :=
    orderPoly_eq _ hs fun d hd h => of_not_not fun hn => (ne_of_gt h) (outside_zero hm hk ha hd hn)
  rw [pad,ho,prod_insert h1,cyclotomic_one,
    show nodeCap m k 1 + 1 = k by simp only [nodeCap,if_true]; omega,
    mul_assoc,listPoly,← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun d hd => by rw [nodeCap,if_neg (hs _ hd).ne_one,pow_succ])

theorem period_shape (hs : ∀ i ∈ s, IsPrimePow i) (hp : 0 < (pad m k s).natDegree) :
    period m k s = spacing (s.filter fun d => ¬2 ∣ d) * 2^binaryPower m k s ∧
    IsLeast {i : ℕ | (pad m k s).natDegree < 2 ^ i} (binaryPower m k s) := by
  refine ⟨?_,binaryPower_gt m k s,?_⟩
  · rw [spacing_eq (fun _ hd => hs _ (mem_filter.mp hd).1)]
    rfl
  · intro j hj
    exact (Nat.lt_pow_iff_log_lt (by decide : 1 < 2) hp.ne').mp hj

theorem finite_factor (hs : ∀ i ∈ s, IsPrimePow i) (hd : d ∈ insert 1 s) :
    cyclotomic d F₂ ∣ (X^(oddPeriod s)-1)^d.totient := by
  by_cases he : 2 ∣ d
  · have hh : d ∈ s := (mem_insert.mp hd).resolve_left (by rintro rfl; norm_num at he)
    obtain ⟨i,rfl⟩ := even_power (hs _ hh) he
    rw [binary_prime,Nat.totient_prime_pow_succ Nat.prime_two,show 2-1=1 by decide,mul_one]
    apply pow_dvd_pow_of_dvd
    simpa only [pow_one] using (diff_dvd (R := F₂) (one_dvd (oddPeriod s)))
  · rcases mem_insert.mp hd with rfl|hi
    · rw [cyclotomic_one,Nat.totient_one,pow_one]
      simpa only [pow_one] using (diff_dvd (R := F₂) (one_dvd (oddPeriod s)))
    exact ((cyclotomic.dvd_X_pow_sub_one d F₂).trans (diff_dvd (oddPeriod_dvd hi he))).trans
      (dvd_pow_self _ (Nat.totient_pos.mpr (hs _ hi).pos).ne')

theorem thirty_four (hm : 2 ≤ m) (hk0 : 0 < k) (hk : k ≤ cap m) (ha : Allowed m a)
    (hd : ordinary m k a ∣ h) :
    (pad m k (retained m k a)).map modTwo ∣ ones F₂ h := by
  let t := retained m k a
  have hh : (pad m k t).map modTwo ∣ (X^(oddPeriod t)-1)^(pad m k t).natDegree := by
    unfold t
    rw [finite_factors hm hk0 hk ha,Polynomial.map_prod,natDegree_prod_of_monic _ _
      (fun d _ => (cyclotomic.monic d ℤ).pow _),← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro d he
    rw [natDegree_pow,natDegree_cyclotomic,Polynomial.map_pow,map_cyclotomic,
      mul_comm (nodeCap _ _ _ + 1),pow_mul]
    exact pow_dvd_pow_of_dvd (finite_factor (fun _ hi => powers_primePow hi) he) _
  have hx : (X-1:F₂[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:F₂)
  apply (mul_dvd_mul_iff_right hx).mp
  rw [ones,geom_sum_mul]
  have he : (X-1:F₂[X]) ∣ X^(oddPeriod t)-1 := by
    simpa only [pow_one] using (diff_dvd (R := F₂) (one_dvd (oddPeriod t)))
  refine (mul_dvd_mul hh he).trans ?_
  rw [← pow_succ]
  refine (pow_dvd_pow _ (binaryPower_gt m k t)).trans ?_
  rw [binary_diff]
  exact diff_dvd hd

theorem ordinary_shape (hm : 2 ≤ m) (hk0 : 0 < k) (hk : k ≤ cap m) (a : ℝ) :
    let s := retained m k a
    ordinary m k a = spacing (s.filter fun d => ¬2 ∣ d) * 2^binaryPower m k s ∧
    IsLeast {i : ℕ | (pad m k s).natDegree < 2 ^ i} (binaryPower m k s) := by
  apply period_shape (fun _ hd => powers_primePow hd)
  have he : (X-1:ℤ[X]) ∣ pad m k (retained m k a) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hk0.ne') _) _
  have hx : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  exact (show 0 < (X-1:ℤ[X]).natDegree by omega).trans_le (natDegree_le_of_dvd he
    ((order_monic_cap hm hk).mul (list_monic _)).ne_zero)

theorem Success.center {n : ℕ} {r : Bool} {G : ℤ[X]} (hm : 2 ≤ m) (hn : InBlock m n)
    (ha : Allowed m a) (hd : ordinary m k a ∣ h) (ho : Success m n k r a 1 G) :
    Success m (n+2*h) k r a 1 (X^h*G) := by
  obtain ⟨hk0,hk,⟨hp,hr⟩,w,hw,hg⟩ := ho
  refine ⟨hk0,hk,⟨hp.shift (thirty_four hm hk0 hk ha hd),?_⟩,_,?_,hg.center h⟩
  · intro he
    have := hp.degree hn.pos (order_monic_cap hm hk)
    rw [show n+2*h-1-(orderPoly m k).natDegree = n-1-(orderPoly m k).natDegree+2*h by omega]
    exact (hr he).shift (fun _ hi => (powers_primePow hi).pos) _
  · intro j _
    by_cases hh : j ∈ Margin.inside n h
    · obtain ⟨hl,hh⟩ := mem_Ico.mp hh
      have he := Margin.inside_shift (u := w) h (show j-h < n by omega)
      rw [Nat.add_sub_of_le hl] at he
      rw [he]
      exact hw _ (by omega)
    rw [Margin.outside hh,abs_zero]
    exact zero_le_one

end
end Arithmetic
