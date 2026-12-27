import XII.Cutoff

/-! Upward inclusion for the forced factors and downward closure for the enlarged list. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k t d P Q : ℕ}

@[simp] theorem copies_one (n k : ℕ) : copies n k 1 = k := by simp [copies]
@[simp] theorem raised_one (n k : ℕ) : raised n k 1 = k+1 := by simp [raised]
@[simp] theorem force_one (n k : ℕ) : force n k 1 = k := by simp [force]

theorem copies_pp (hd : IsPrimePow d) (n k : ℕ) : copies n k d = pureCount n k d :=
  by simp [copies,hd.ne_one,hd]

theorem raised_pp (hd : IsPrimePow d) (n k : ℕ) : raised n k d = pureCount n k d :=
  by simp [raised,hd.ne_one,copies_pp hd]

theorem raised_of_ne (hd : d ≠ 1) (n k : ℕ) : raised n k d = copies n k d := if_neg hd

theorem force_pp (hd : IsPrimePow d) (n k : ℕ) : force n k d = b n k d :=
  by simp [force,hd.ne_one,hd]

theorem copies_le_raised (n k d : ℕ) : copies n k d ≤ raised n k d := by
  by_cases e : d = 1
  · simp [e]
  rw [raised_of_ne e]

theorem pure_pos : 0 < pureCount n k d ↔ level k ≤ score k d := by
  unfold pureCount
  split_ifs <;> simp_all

theorem pure_anti (hp : IsPrimePow P) (h : d ∣ P) (he : d ≠ 1) (n k : ℕ) :
    pureCount n k P ≤ pureCount n k d := by
  have hh := score_anti hp h he k
  have hb := b_mono hh n
  unfold pureCount
  by_cases hs : level k ≤ score k P
  · rw [if_pos hs,if_pos (hs.trans hh)]
    split_ifs <;> omega
  rw [if_neg hs]
  exact Nat.zero_le _

theorem Range.forced_listed (h : Range n k) (hb : 0 < b n k d) :
    level k ≤ score k d := by
  have he := (b_pos h.pos h.order.le).mp hb
  linarith [level_pos h.pos,h.large]

theorem Range.free (h : Range n k) (hd : IsPrimePow d) :
    b n k d ≤ copies n k d ∧ copies n k d ≤ b n k d + 2 := by
  rw [copies_pp hd,pureCount]
  rcases Nat.eq_zero_or_pos (b n k d) with e|e
  · rw [e]
    split_ifs <;> omega
  rw [if_pos (h.forced_listed e),if_neg e.ne']
  omega

theorem Range.force_le (h : Range n k) (d : ℕ) : force n k d ≤ copies n k d := by
  by_cases e : d = 1
  · simp [e]
  by_cases hd : IsPrimePow d
  · rw [force_pp hd]
    exact (h.free hd).1
  simp [force,e,hd]

theorem list_cases (hd : 0 < raised n k d) :
    d = 1 ∨ (IsPrimePow d ∧ level k ≤ score k d) ∨ Mixed n k d := by
  by_cases e : d = 1
  · exact Or.inl e
  rw [raised_of_ne e,copies,if_neg e] at hd
  by_cases hp : IsPrimePow d
  · rw [if_pos hp] at hd
    exact Or.inr (Or.inl ⟨hp,pure_pos.mp hd⟩)
  rw [if_neg hp] at hd
  by_cases hm : Mixed n k d
  · exact Or.inr (Or.inr hm)
  simp [hm] at hd

theorem Range.support (h : Range n k) : F167.Supported (raised n k) (4*k) := by
  intro d hd
  have := h.pos
  by_contra ht
  rcases list_cases (Nat.pos_of_ne_zero ht) with he|⟨hp,hu⟩|⟨P,Q,hp,rfl,hu⟩
  · omega
  · have := cutoff_power h.pos hp hu
    omega
  exact (not_le_of_gt hd) (h.mix_four hp hu)

theorem Range.cover (h : Range n k) : F167.Supported (copies n k) (4*k) :=
  fun d hd => Nat.eq_zero_of_le_zero ((copies_le_raised n k d).trans (h.support d hd).le)

theorem Range.force_cover (h : Range n k) : F167.Supported (force n k) (4*k) :=
  fun d hd => Nat.eq_zero_of_le_zero ((h.force_le d).trans (h.cover d hd).le)

theorem Range.max (h : Range n k) (d : ℕ) : raised n k d ≤ k+1 := by
  by_cases e : d = 1
  · simp [e]
  rw [raised_of_ne e]
  by_cases hd : IsPrimePow d
  · have := (h.free hd).2
    have := h.b_lt hd
    omega
  rw [copies,if_neg e,if_neg hd]
  split <;> omega

theorem Range.mono (h : Range n k) : F167.Decreasing (raised n k) := by
  intro d t _ ht
  by_cases e : d = 1
  · rw [e,raised_one]
    exact h.max t
  rcases Nat.eq_zero_or_pos (raised n k t) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  rcases list_cases hz with rfl|⟨hp,_⟩|⟨P,Q,hp,rfl,hu⟩
  · exact (e (Nat.eq_one_of_dvd_one ht)).elim
  · rw [raised_pp hp,raised_pp (hp.dvd ht e)]
    exact pure_anti hp ht e n k
  rw [raised_of_ne hp.ne,hp.copies_eq,if_pos hu,raised_of_ne e]
  by_cases hd : IsPrimePow d
  · rw [copies_pp hd]
    apply pure_pos.mpr
    rcases hp.parts hd ht with hdv|hdv
    · exact (hu.trans (h.mix_control hp)).trans (score_anti hp.left hdv e k)
    rw [mix_comm] at hu
    exact (hu.trans (h.mix_control hp.swap)).trans (score_anti hp.right hdv e k)
  obtain ⟨A,B,ha,hb,rfl⟩ := Nat.dvd_mul.mp ht
  have ha' : A ≠ 1 := by
    intro he
    rw [he,one_mul] at hd e
    exact hd (hp.right.dvd hb e)
  have hb' : B ≠ 1 := by
    intro he
    rw [he,mul_one] at hd e
    exact hd (hp.left.dvd ha e)
  have hab := hp.divisors ha hb ha' hb'
  rw [hab.copies_eq,if_pos (hu.trans (hp.mix_anti hab ha hb n k))]

end
end XII
