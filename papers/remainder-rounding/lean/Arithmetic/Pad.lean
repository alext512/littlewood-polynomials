import Arithmetic.Price
import Arithmetic.Scalar
import Arithmetic.Realization

namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k d : ℕ} {a : ℝ} {s t : Finset ℕ}

def productPoly (m k : ℕ) (s : Finset ℕ) :=
  ∏ d ∈ s, cyclotomic d ℤ ^ (mult m k d + 1)

def pad (m k : ℕ) (s : Finset ℕ) := orderPoly m k * listPoly s

def scalarProduct (m k : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ d ∈ s, d.minFac ^ (mult m k d + 1)

def scalar (m k d : ℕ) (s : Finset ℕ) :=
  d.minFac ^ (k / d.totient+1) * scalarProduct m k (s.filter fun e => d.minFac = e.minFac)

theorem pad_dvd (m k : ℕ) (h : s ⊆ t) : pad m k s ∣ pad m k t :=
  mul_dvd_mul_left _ (list_dvd h)

theorem pad_insert (h : d ∉ s) : pad m k (insert d s) = pad m k s * cyclotomic d ℤ := by
  rw [pad,listPoly,prod_insert h,pad,listPoly,mul_comm (cyclotomic d ℤ),mul_assoc]

theorem pad_eq (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) :
    pad m k s = (X-1)^k * productPoly m k s := by
  have hg := hm.1
  have hb : k ≤ 2*block m := (hm.order_le hk).trans (by omega)
  have he : 0 < a := (eps_pos (by omega : 2 ≤ m)).trans_le ha.1
  have he' : a ≤ 1 := ha.2.trans (by norm_num)
  rw [pad,orderPoly_retained (by omega) hb he he',mul_assoc,productPoly]
  have hw : (∏ i ∈ retained m k a, cyclotomic i ℤ ^ mult m k i) =
      ∏ i ∈ s, cyclotomic i ℤ ^ mult m k i := by
    apply prod_subset hs
    intro i hi h
    have hz : mult m k i = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      h (mult_retained (by omega) hb he he' (powers_primePow (ht hi)) hpos)
    rw [hz,pow_zero]
  rw [hw,listPoly,← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun _ _ => (pow_succ _ _).symm)

theorem pad_monic (hm : Room m) (hk : k ≤ cap m) (s : Finset ℕ) : (pad m k s).Monic := by
  have := hm.1
  exact (order_monic (by omega) ((hm.order_le hk).trans (by omega))).mul (list_monic s)

theorem pad_degree (hm : Room m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (pad m k s).natDegree + 1 ≤ m^14 :=
  (Nat.add_le_add_right natDegree_mul_le _).trans
    (total_size hm.1 hm.2.1 hk ((hm.order_le hk).trans (by omega)) hs)

theorem pad_reverse (hm : Room m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (pad m k s).reverse = C ((-1:ℤ)^k) * pad m k s := by
  have := hm.1
  rw [pad,reverse_mul_of_domain,reverse_order (by omega) ((hm.order_le hk).trans (by omega)),
    reverse_list _ (fun i hi => powers_primePow (hs hi)),mul_assoc]

theorem scalarProduct_pos (m k : ℕ) (s : Finset ℕ) : 0 < scalarProduct m k s :=
  prod_pos fun d _ => pow_pos (Nat.minFac_pos d) _

theorem scalar_pos (m k d : ℕ) (s : Finset ℕ) : 0 < scalar m k d s :=
  mul_pos (pow_pos (Nat.minFac_pos _) _) (scalarProduct_pos _ _ _)

theorem product_eval (m k : ℕ) (hs : ∀ i ∈ s, IsPrimePow i) :
    eval 1 (productPoly m k s) = (scalarProduct m k s : ℤ) := by
  rw [productPoly,eval_prod,scalarProduct,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  obtain ⟨p,j,hp,rfl⟩ := power_cases (hs i hi)
  letI : Fact p.Prime := ⟨hp⟩
  rw [eval_pow,eval_one_cyclotomic_prime_pow,minFac_pow_succ hp,Nat.cast_pow]

theorem log_scalarProduct (m k : ℕ) (s : Finset ℕ) :
    Real.log (scalarProduct m k s) = ∑ d ∈ s, price m k d := by
  rw [scalarProduct,Nat.cast_prod,Real.log_prod]
  · exact sum_congr rfl fun i _ => by rw [Nat.cast_pow,Real.log_pow,price]; push_cast; rfl
  · intro i _
    have := Nat.minFac_pos i
    positivity

theorem scalarProduct_le (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (scalarProduct m k s : ℝ) ≤ Real.exp k := by
  rw [← Real.log_le_log_iff (by exact_mod_cast scalarProduct_pos _ _ _) (Real.exp_pos _),
    Real.log_exp,log_scalarProduct]
  exact total_price hm hk hs

theorem scalar_le (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) (hd : d ∈ extra m k) :
    (scalar m k d s : ℝ) ≤ Real.exp (score k d + width m / 8) := by
  have hp := powers_primePow hd
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have he : ((k/d.totient:ℕ):ℝ) * Real.log d.minFac ≤ score k d := by
    rw [score,le_div_iff₀ hφ,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self k d.totient)
      (Real.log_natCast_nonneg _)
  let t := s.filter fun i => d.minFac = i.minFac
  have hu := same_price hm hk (Nat.minFac_prime hp.ne_one) (s := t)
    ((filter_subset _ _).trans hs) fun i hi => (mem_filter.mp hi).2.symm
  have h0 := Nat.minFac_pos d
  change (↑(d.minFac ^ (k/d.totient+1) * scalarProduct m k t):ℝ) ≤ _
  rw [← Real.log_le_log_iff (by have := scalarProduct_pos m k t; positivity) (Real.exp_pos _),
    Real.log_exp,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity)
    (by exact_mod_cast (scalarProduct_pos m k t).ne'),Real.log_pow,log_scalarProduct]
  push_cast
  linarith [log_min_extra hm.room hk hd,hm.small,hm.log_one]

theorem scalar_mem (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : d ∈ extra m k) (hn : d ∉ s) :
    ScalarIn (cyclotomic d ℤ) (pad m k s) (scalar m k d s) := by
  rw [pad_eq hm hk ha hs ht,scalar]
  apply (scalar_first_pow (powers_primePow hd) k).mul
  rw [scalarProduct,prod_filter,productPoly]
  apply ScalarIn.prod
  intro i hi
  have he := (scalar_cyclo (powers_primePow hd) (powers_primePow (ht hi))
    (show d ≠ i by rintro rfl; contradiction)).pow (mult m k i + 1)
  split_ifs with h
  · simpa only [if_pos h,h] using he
  · simpa only [if_neg h,one_pow] using he

end
end Arithmetic
