import LocalXII.Dyads

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j g u : ℕ} {w : ℕ → ℤ} {Q : ℤ[X]}

theorem force (hn : 0 < n) (hw : Obstruction.Signs n w)
    (he : Obstruction.polynomial n w = (X-1)^k * Q)
    (hd : IsPrimePow d) (gap : j * Real.log (n:ℝ) < score k d) :
    cyclotomic d ℤ ^ j ∣ Q := by
  have h : ∀ i < j, cyclotomic d ℤ ∣ hasseDeriv i Q := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_contra hb
      obtain ⟨z,hz,hbound⟩ := large_conjugate hd k hb
      have low : ∀ l < i, aeval z (hasseDeriv l Q) = 0 := fun l hl =>
        (cyclo_dvd_iff hd.pos hz _).mp (ih l hl (hl.trans hi))
      have ht := hasse_bound hw i (primitive_norm hd.pos hz)
      have hpow : (n.choose (i+1) : ℝ) ≤ (n:ℝ)^j := by
        exact_mod_cast (Nat.choose_le_pow n (i+1)).trans
          (Nat.pow_le_pow_right hn hi)
      have strict : (n:ℝ)^j < Real.exp (score k d) := by
        rw [← Real.log_lt_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
        exact gap
      rw [he,hasse_mul_flat z _ _ low,_root_.map_pow,_root_.map_sub,
        aeval_X,map_one] at ht
      exact (not_lt_of_ge hbound) ((ht.trans hpow).trans_lt strict)
  exact (cyclo_dvd_pow hd.pos Q).mpr fun _ hz i hi => (cyclo_dvd_iff hd.pos hz _).mp (h i hi)

theorem score_dyad (hd : IsPrimePow (2*g)) :
    score k (2*g) = logTwoRate k g := by
  obtain ⟨i,rfl⟩ := dyad_iff.mp hd
  rw [← pow_succ',score,Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.pow_minFac (Nat.succ_ne_zero _),show Nat.minFac 2 = 2 by decide]
  simp [logTwoRate]

theorem dyad_force (hn : 0 < n) (hw : Obstruction.Signs n w)
    (he : Obstruction.polynomial n w = (X-1)^k * Q)
    (gap : Real.log (n:ℝ) < logTwoRate k u) :
    (X-1:Two[X])^spend u ∣ Q.map modTwo := by
  have ineq : (u:ℝ)*Real.log n < (k:ℝ) * Real.log 2 := by
    have hu : 0 < u := Nat.pos_of_ne_zero fun eq =>
      (not_lt_of_ge (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)))
        (by simpa [logTwoRate,eq] using gap)
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp gap
  have step (g) (hg : g ∈ dyads u) : cyclotomic (2*g) ℤ ^ (u/g) ∣ Q := by
    obtain ⟨pos,_,pp⟩ := mem_dyads.mp hg
    apply force hn hw he pp
    rw [score_dyad pp,logTwoRate,lt_div_iff₀ (by positivity),mul_right_comm]
    refine lt_of_le_of_lt ?_ ineq
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self u g)
      (Real.log_nonneg (by exact_mod_cast hn))
  have pack := cyclo_prod_dvd (Q:=Q) ((dyads u).image fun g => 2*g)
    (fun s => u/(s/2)) (by
      intro s hs
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hs
      simpa using step g hg)
  rw [prod_image (fun _ _ _ _ he => by omega)] at pack
  have hp := Polynomial.map_dvd modTwo pack
  rw [Polynomial.map_prod] at hp
  convert hp using 1
  unfold spend
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun g hg => by
    rw [Polynomial.map_pow,map_cyclotomic,reduce_dyad (mem_dyads.mp hg).2.2,pow_mul]
    simp

theorem odd_force (hn : 0 < n) (hw : Obstruction.Signs n w)
    (he : Obstruction.polynomial n w = (X-1)^k * Q)
    (hd : IsPrimePow d) (odd : ¬2 ∣ d) (miss : ¬d ∣ n) :
    score k d ≤ Real.log (n:ℝ) := by
  by_contra! h
  have c := force (j:=1) hn hw he hd (by simpa using h)
  rw [pow_one] at c
  apply miss
  apply odd_cyclo_dvd hd.pos odd
  rw [← signs_parity hw,he]
  have z := Polynomial.map_dvd modTwo (dvd_mul_of_dvd_right c ((X-1:ℤ[X])^k))
  rwa [map_cyclotomic] at z

end Spec

end
end LocalXII
