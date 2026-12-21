import Sw.Collect

namespace Shortest
open Polynomial Finset Rays

variable {p m φ e k : ℕ} {F G : ℤ[X]}

theorem Level.lower (l : k ≤ e) (h : Level p φ e F) : Level p φ k F := by
  induction h with
  | term a b g h => exact .term _ _ _ (l.trans h)
  | add _ _ h1 h2 => exact .add h1 h2

theorem Level.neg (h : Level p φ e F) : Level p φ e (-F) :=
  h.of_dvd (dvd_neg.mpr (dvd_refl _))

theorem Level.zero (p φ e : ℕ) : Level p φ e 0 :=
  (Level.linear p φ e).of_dvd (dvd_zero _)

theorem exchange_term (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (hφ : m ≤ φ) (i : ℕ) (hi : i ∈ Ico 1 (p*m)) :
    ∃ G : ℤ[X], C (((p*m).choose i):ℤ) * (X-1)^i = C (p:ℤ)*G ∧ Level p φ m G := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  by_cases h : m ≤ i
  · have hd : (p:ℤ) ∣ ((p*m).choose i:ℤ) := Int.ofNat_dvd.mpr (one_factor hp hm hl hu)
    obtain ⟨z,hz⟩ := hd
    refine ⟨(X-1)^i*C z,?_,((Level.linear p φ i).lower h).of_dvd (dvd_mul_right _ _)⟩
    rw [hz,map_mul]
    ring
  · have hd : (p:ℤ)^2 ∣ ((p*m).choose i:ℤ) := by
      rw [← Nat.cast_pow]
      exact Int.ofNat_dvd.mpr (two_factors hp hm hl (by omega))
    obtain ⟨z,hz⟩ := hd
    refine ⟨C (p:ℤ)*((X-1)^i*C z),?_,?_⟩
    · rw [hz,map_mul,map_pow]
      ring
    · simpa only [pow_one] using Level.term (p:=p) (φ:=φ) (n:=m) 1 i (C z)
        (by rw [one_mul]; omega)

theorem exchange_sum (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (hφ : m ≤ φ) (S : Finset ℕ) (hs : S ⊆ Ico 1 (p*m)) :
    ∃ G : ℤ[X], (∑ i ∈ S, C (((p*m).choose i):ℤ) * (X-1)^i) = C (p:ℤ)*G ∧
        Level p φ m G := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,Level.zero _ _ _⟩
  | @insert j S hj ih =>
    obtain ⟨f,hf,lf⟩ := exchange_term hp hm hφ j (hs (mem_insert_self _ _))
    obtain ⟨g,hg,lg⟩ := ih (fun i hi => hs (mem_insert_of_mem hi))
    exact ⟨f+g, by rw [sum_insert hj,hf,hg,mul_add],.add lf lg⟩

theorem split_top {q : ℕ} (hq : 0 < q) :
    (X^q-1:ℤ[X]) = (X-1)^q + ∑ i ∈ Ico 1 q, C (q.choose i:ℤ) * (X-1)^i := by
  have he := add_pow ((X:ℤ[X])-1) 1 q
  rw [sub_add_cancel,sum_range_succ,← sum_range_add_sum_Ico _ (show 1 ≤ q from hq)] at he
  simp only [one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one,pow_zero,
    Nat.choose_self,sum_range_one] at he
  have hz (i : ℕ) : ((X:ℤ[X])-1)^i * (q.choose i:ℤ[X]) =
      C (q.choose i:ℤ) * (X-1)^i := by rw [map_natCast,mul_comm]
  simp_rw [hz] at he
  rw [he]
  ring

theorem exchange (hp : Nat.Prime p) (hm : ∃ t, m = p^t) :
    ∃ G, (X-1)^(p*m) = (X^(p*m)-1) + C (p:ℤ)*G ∧ Level p ((p-1)*m) m G := by
  have hm0 : 0 < m := by
    obtain ⟨t,rfl⟩ := hm
    exact Nat.pow_pos hp.pos
  obtain ⟨g,hg,lg⟩ := exchange_sum hp hm (jump_size hp).2 _ (Subset.refl _)
  refine ⟨-g,?_,lg.neg⟩
  rw [split_top (Nat.mul_pos hp.pos hm0),hg,mul_neg,add_neg_cancel_right]

end Shortest
