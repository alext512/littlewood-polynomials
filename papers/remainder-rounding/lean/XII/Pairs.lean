import XII.Charges

/-! Divisors of a two-base order and uniqueness up to interchange. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d P Q A B : ℕ}

theorem pp_base (hd : IsPrimePow d) (hpp : IsPrimePow P) (h : d ∣ P) :
    d.minFac = P.minFac := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hpp
  rw [minFac_pow_succ hp]
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hd.ne_one) hp).mp
    ((Nat.minFac_prime hd.ne_one).dvd_of_dvd_pow ((Nat.minFac_dvd d).trans h))

theorem rate_anti (hp : IsPrimePow P) (h : d ∣ P) (he : d ≠ 1) : rate P ≤ rate d := by
  have hd := hp.dvd h he
  rw [rate,rate,pp_base hd hp h]
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
    (by exact_mod_cast Nat.totient_pos.mpr hd.pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hp.pos) (Nat.totient_dvd_of_dvd h))

theorem score_anti (hp : IsPrimePow P) (h : d ∣ P) (he : d ≠ 1) (k : ℕ) :
    score k P ≤ score k d := by
  rw [score_eq,score_eq]
  exact mul_le_mul_of_nonneg_left (rate_anti hp h he) (by positivity)

theorem Pair.swap (h : Pair P Q) : Pair Q P := ⟨h.right,h.left,Ne.symm h.diff⟩

theorem Pair.coprime (h : Pair P Q) : P.Coprime Q := by
  obtain ⟨hl,hr,hd⟩ := h
  obtain ⟨p,i,hp,rfl⟩ := power_cases hl
  obtain ⟨q,j,hq,rfl⟩ := power_cases hr
  rw [minFac_pow_succ hp,minFac_pow_succ hq] at hd
  exact ((Nat.coprime_primes hp hq).mpr hd).pow _ _

theorem Pair.ne (h : Pair P Q) : P*Q ≠ 1 :=
  ne_of_gt (h.left.one_lt.trans_le (Nat.le_mul_of_pos_right _ h.right.pos))

theorem Pair.not_pp (h : Pair P Q) : ¬IsPrimePow (P*Q) := by
  intro he
  exact h.diff ((pp_base h.left he (dvd_mul_right _ _)).trans
    (pp_base h.right he (dvd_mul_left _ _)).symm)

theorem Pair.divisors (h : Pair P Q) (ha : A ∣ P) (hb : B ∣ Q)
    (ha' : A ≠ 1) (hb' : B ≠ 1) : Pair A B := by
  have hl := h.left.dvd ha ha'
  have hr := h.right.dvd hb hb'
  refine ⟨hl,hr,?_⟩
  rw [pp_base hl h.left ha,pp_base hr h.right hb]
  exact h.diff

theorem Pair.parts (h : Pair P Q) (hd : IsPrimePow d) (hdiv : d ∣ P*Q) :
    d ∣ P ∨ d ∣ Q := by
  by_cases he : d.minFac = P.minFac
  · have hdq : Pair d Q := ⟨hd,h.right,by rw [he]; exact h.diff⟩
    exact Or.inl (hdq.coprime.dvd_of_dvd_mul_right hdiv)
  exact Or.inr ((show Pair d P from ⟨hd,h.left,he⟩).coprime.dvd_of_dvd_mul_left hdiv)

theorem Pair.dvd_pair (h : Pair P Q) (hab : Pair A B) (hd : A*B ∣ P*Q) :
    (A ∣ P ∧ B ∣ Q) ∨ (A ∣ Q ∧ B ∣ P) := by
  rcases h.parts hab.left ((dvd_mul_right _ _).trans hd) with ha|ha <;>
    rcases h.parts hab.right ((dvd_mul_left _ _).trans hd) with hb|hb
  · exact (hab.diff ((pp_base hab.left h.left ha).trans
      (pp_base hab.right h.left hb).symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hab.diff ((pp_base hab.left h.right ha).trans
      (pp_base hab.right h.right hb).symm)).elim

theorem Pair.unique (h : Pair P Q) (hab : Pair A B) (he : P*Q = A*B) :
    (P = A ∧ Q = B) ∨ (P = B ∧ Q = A) := by
  rcases h.dvd_pair hab (dvd_of_eq he.symm) with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases hab.dvd_pair h (dvd_of_eq he) with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact Or.inl ⟨Nat.dvd_antisymm hp ha,Nat.dvd_antisymm hq hb⟩
  · exact (hab.diff ((pp_base hab.left h.left ha).trans (pp_base h.left hab.right hp))).elim
  · exact (hab.diff ((pp_base hab.left h.right ha).trans (pp_base h.right hab.right hq))).elim
  · exact Or.inr ⟨Nat.dvd_antisymm hp hb,Nat.dvd_antisymm hq ha⟩

theorem mix_comm (n k P Q : ℕ) : mix n k P Q = mix n k Q P := by
  simp only [mix,add_comm]

theorem Pair.mix_anti (h : Pair P Q) (hab : Pair A B) (ha : A ∣ P) (hb : B ∣ Q)
    (n k : ℕ) : mix n k P Q ≤ mix n k A B := by
  unfold mix
  apply add_le_add
  · exact mul_le_mul (by exact_mod_cast b_mono (score_anti h.left ha hab.left.ne_one k) n)
      (rate_anti h.right hb hab.right.ne_one) (rate_pos h.right).le (by positivity)
  exact mul_le_mul (by exact_mod_cast b_mono (score_anti h.right hb hab.right.ne_one k) n)
    (rate_anti h.left ha hab.left.ne_one) (rate_pos h.left).le (by positivity)

theorem Pair.mixed_iff (h : Pair P Q) : Mixed n k (P*Q) ↔ level k ≤ mix n k P Q := by
  refine ⟨?_,fun hu => ⟨P,Q,h,rfl,hu⟩⟩
  rintro ⟨A,B,hab,he,hu⟩
  rcases h.unique hab he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hu
  rwa [mix_comm]

theorem Pair.copies_eq (h : Pair P Q) (n k : ℕ) :
    copies n k (P*Q) = if level k ≤ mix n k P Q then 1 else 0 := by
  simp only [copies,if_neg h.ne,if_neg h.not_pp,h.mixed_iff]

theorem Pair.totient_le (h : Pair P Q) : P*Q ≤ 4*(P*Q).totient := by
  rw [Nat.totient_mul h.coprime]
  exact (Nat.mul_le_mul (twice_totient h.left) (twice_totient h.right)).trans (by ring_nf; rfl)

end
end XII
