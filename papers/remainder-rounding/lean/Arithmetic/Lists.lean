import Arithmetic.Definitions

/-! Exact enumeration and the strict factorial test. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k d e p i j : ℕ} {a u : ℝ}

theorem block_pos (m : ℕ) : 0 < block m := by
  unfold block
  positivity

theorem block_succ (m : ℕ) : block (m+1) = 2 * block m := by
  unfold block
  rw [pow_succ']

theorem scale_eq (m : ℕ) : scale m = (m : ℝ) * Real.log 2 := by
  simp [scale,block,Real.log_pow]

theorem scale_pos (hm : 0 < m) : 0 < scale m := by
  rw [scale_eq]
  exact mul_pos (by exact_mod_cast hm) (Real.log_pos (by norm_num))

theorem InBlock.pos (hn : InBlock m n) : 0 < n := (block_pos m).trans_le hn.1

theorem minFac_pow_succ (hp : p.Prime) (i : ℕ) :
    (p^(i+1)).minFac = p := by
  have h : IsPrimePow (p^(i+1)) := hp.isPrimePow.pow (by omega)
  have f := Nat.minFac_prime h.ne_one
  exact (Nat.prime_dvd_prime_iff_eq f hp).mp (f.dvd_of_dvd_pow (Nat.minFac_dvd _))

theorem power_cases (hd : IsPrimePow d) :
    ∃ p i : ℕ, p.Prime ∧ d = p^(i+1) := by
  obtain ⟨p,i,hp,hi,h⟩ := (isPrimePow_nat_iff d).mp hd
  cases i with
  | zero => omega
  | succ i => exact ⟨p,i,hp,h.symm⟩

theorem twice_totient (hd : IsPrimePow d) : d ≤ 2 * d.totient := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [Nat.totient_prime_pow_succ hp,pow_succ,mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

theorem score_pos (hk : 0 < k) (hd : IsPrimePow d) : 0 < score k d := by
  have h : (1:ℝ) < d.minFac := by exact_mod_cast (Nat.minFac_prime hd.ne_one).one_lt
  exact div_pos (mul_pos (by exact_mod_cast hk) (Real.log_pos h))
    (by exact_mod_cast Nat.totient_pos.mpr hd.pos)

theorem score_mono {l : ℕ} (h : k ≤ l) (d : ℕ) : score k d ≤ score l d := by
  have hp : (1:ℝ) ≤ d.minFac := by exact_mod_cast Nat.minFac_pos d
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.log_nonneg hp)) (by positivity)

theorem power_bound (hu : 0 < u) (hd : IsPrimePow d) (hs : u ≤ score k d) :
    (d : ℝ) ≤ (4 * (k : ℝ) / u)^2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  have hroot := Real.sqrt_pos.mpr hd0
  have hlog : Real.log (d.minFac : ℝ) ≤ 2 * Real.sqrt d := by
    calc
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (by exact_mod_cast Nat.minFac_pos d)
        (by exact_mod_cast Nat.minFac_le hd.pos)
      _ = 2 * Real.log (Real.sqrt d) := by rw [Real.log_sqrt hd0.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self hroot.le) (by norm_num)
  have ha := (le_div_iff₀ hφ).mp hs
  have hb : (d : ℝ) ≤ 2 * d.totient := by exact_mod_cast twice_totient hd
  have hsqrt : Real.sqrt d ≤ 4 * (k : ℝ) / u := by
    apply (le_div_iff₀ hu).mpr
    apply le_of_mul_le_mul_right _ hroot
    calc
      _ = u * d := by rw [mul_right_comm,sq (Real.sqrt d) |>.symm,Real.sq_sqrt hd0.le,mul_comm]
      _ ≤ u * (2 * d.totient) := by gcongr
      _ = 2 * (u * d.totient) := by ring
      _ ≤ 2 * (k * Real.log (d.minFac : ℝ)) := by gcongr
      _ ≤ 2 * (k * (2 * Real.sqrt d)) := by gcongr
      _ = _ := by ring
  calc
    _ = (Real.sqrt d)^2 := (Real.sq_sqrt hd0.le).symm
    _ ≤ _ := by gcongr

theorem mem_powers (hu : 0 < u) : d ∈ powers k u ↔ IsPrimePow d ∧ u ≤ score k d := by
  rw [powers,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor (power_bound hu h.1 h.2), h⟩⟩

theorem powers_primePow (h : d ∈ powers k u) : IsPrimePow d :=
  (mem_filter.mp h).2.1

theorem mem_retained (hm : 0 < m) (ha : 0 < a) :
    d ∈ retained m k a ↔ IsPrimePow d ∧ a * scale m ≤ score k d :=
  mem_powers (mul_pos ha (scale_pos hm))

theorem mem_orders : j ∈ orders m k d ↔ j ≤ k ∧ cost m j < Real.exp (score k d) := by
  simp [orders,Nat.lt_succ_iff]

theorem mult_le (m k d : ℕ) : mult m k d ≤ k :=
  Finset.sup_le fun _ hj => (mem_orders.mp hj).1

theorem mult_lower (hj : j ≤ k) (h : cost m j < Real.exp (score k d)) : j ≤ mult m k d :=
  Finset.le_sup (f := id) (mem_orders.mpr ⟨hj,h⟩)

theorem mult_mono_score (h : score k d ≤ score k e) : mult m k d ≤ mult m k e := by
  apply Finset.sup_le
  intro j hj
  obtain ⟨hj,ht⟩ := mem_orders.mp hj
  exact mult_lower hj (ht.trans_le (Real.exp_le_exp.mpr h))

theorem cost_pos (m j : ℕ) : 0 < cost m j := by
  have := block_pos m
  unfold cost
  positivity

theorem cost_succ (m j : ℕ) :
    cost m (j+1) = cost m j * ((2 * (block m : ℝ)) / ((j : ℝ)+1)) := by
  rw [cost,cost,pow_succ,Nat.factorial_succ]
  push_cast
  rw [div_mul_div_comm,mul_comm (j.factorial : ℝ)]

theorem cost_mono (h : i ≤ j) (hj : j ≤ 2 * block m) : cost m i ≤ cost m j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rw [cost_succ]
    apply le_mul_of_one_le_right (cost_pos _ _).le
    exact (one_le_div (by positivity : 0 < (j:ℝ)+1)).mpr (by exact_mod_cast hj)

theorem below_mult (hk : k ≤ 2 * block m) (hi : 0 < i) (h : i ≤ mult m k d) :
    cost m i < Real.exp (score k d) := by
  obtain ⟨j,hj,hij⟩ := (Finset.le_sup_iff hi).mp h
  obtain ⟨hj,hs⟩ := mem_orders.mp hj
  exact (cost_mono hij (hj.trans hk)).trans_lt hs

theorem cost_one (m : ℕ) : cost m 1 = 2 * (block m : ℝ) := by simp [cost]

theorem mult_pos_iff (hk : 0 < k) (hk' : k ≤ 2 * block m) :
    0 < mult m k d ↔ Real.log (2 * (block m : ℝ)) < score k d := by
  have h := block_pos m
  rw [Real.log_lt_iff_lt_exp (by positivity),← cost_one]
  exact ⟨fun hm => below_mult hk' (by decide : 0 < 1) hm, fun hm => mult_lower hk hm⟩

theorem mult_retained (hm : 0 < m) (hk : k ≤ 2 * block m) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : IsPrimePow d) (hb : 0 < mult m k d) : d ∈ retained m k a := by
  refine (mem_retained hm ha).mpr ⟨hd, ?_⟩
  have hs := (mult_pos_iff (hb.trans_le (mult_le m k d)) hk).mp hb
  refine (mul_le_of_le_one_left (scale_pos hm).le ha').trans ?_
  have h := block_pos m
  exact (Real.log_le_log (by positivity : (0:ℝ) < block m)
    (by linarith [show (0:ℝ) < block m by positivity] : (block m : ℝ) ≤ 2 * block m)).trans hs.le

theorem orderPoly_eq (s : Finset ℕ) (hs : ∀ d ∈ s, IsPrimePow d)
    (hb : ∀ d, IsPrimePow d → 0 < mult m k d → d ∈ s) :
    orderPoly m k = (X-1)^k * ∏ d ∈ s, cyclotomic d ℤ ^ mult m k d := by
  have h : Function.mulSupport (factor m k) ⊆ (s : Set ℕ) := by
    intro d hd
    change factor m k d ≠ 1 at hd
    by_cases hp : IsPrimePow d
    · exact hb d hp (Nat.pos_of_ne_zero (fun hz => hd (by simp [factor,hp,hz])))
    · exact (hd (by simp [factor,hp])).elim
  rw [orderPoly,finprod_eq_prod_of_mulSupport_subset _ h]
  congr 1
  exact prod_congr rfl fun d hd => if_pos (hs d hd)

theorem orderPoly_retained (hm : 0 < m) (hk : k ≤ 2 * block m) (ha : 0 < a) (ha' : a ≤ 1) :
    orderPoly m k = (X-1)^k * ∏ d ∈ retained m k a, cyclotomic d ℤ ^ mult m k d :=
  orderPoly_eq _ (fun _ hd => powers_primePow hd) (fun _ => mult_retained hm hk ha ha')

end
end Arithmetic
