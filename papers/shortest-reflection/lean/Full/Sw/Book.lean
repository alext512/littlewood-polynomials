import Sw.Rim

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {p j k n u d L q G : ℕ} {μ : ℕ → ℕ} {M K X : ℝ}

theorem headroom (a : Cap L k M μ) (pm : 0 ≤ M) (r : Restriction L k q n G μ)
    (hd : d ∈ band L) (hp : Nat.Prime p) (e : d = p^(j+1))
    (cap : K*lg p < X*d.totient)
    (k0 : (k:ℝ)+2*M*lg L ≤ 11/10*K)
    (n0 : 11/10*X ≤ G + lg n - 3 - 4*lg L)
    (w : 0 ≤ lg n - (3+2*lg L)) : μ d ≤ 1 := by
  refine outside a pm r hd hp e ?_ w
  linarith [mul_le_mul_of_nonneg_right k0 (lg_pos p),
    mul_le_mul_of_nonneg_right n0 (Nat.cast_nonneg d.totient)]

structure Limits (L k C U P Q : ℕ) (cut μ : ℕ → ℕ) : Prop where
  fixed : μ 1 = k
  test : ∀ d ∈ band L, 0 < μ d → d < U ∧
    ∃ p j : ℕ, Nat.Prime p ∧ d = p^(j+1) ∧
      (p=P → d ∣ Q ∧ μ d ≤ Q/d) ∧
      (p≠P → d.totient*μ d ≤ C ∧ (p≠2 → cut j < p → μ d ≤ 1))

theorem first_limits (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (nd : 5703028 ≤ lg n) (dv : q ∣ 31^4)
    (r : Restriction (2^88) k q n 2851000 μ) :
    Limits (2^88) k (2^24) (2^25) 31 (31^4) cut31 μ := by
  obtain ⟨a,b⟩ := largeCap lo hi nd dv r
  have s := largeSetting lo hi nd dv
  refine ⟨a.constant,?_⟩
  intro d hd live
  have size := b d hd live
  obtain ⟨p,j,hp,eq,_⟩ := a.prime hd live
  refine ⟨size,p,j,hp,eq,?_,?_⟩
  · rintro rfl
    exact special_31 a hi r nd hd eq live
  · intro ne
    have exc := away (by decide : Nat.Prime 31) ne hp eq dv
    have h : (k:ℝ) ≤ 1028812880431 := by exact_mod_cast hi
    refine ⟨internal a r s (by norm_num) hd hp eq size exc ?_,?_⟩
    · rw [lg_bin]; norm_num; linarith
    · intro h2 g
      have c := every31 hp h2 ne g
      rw [← eq] at c
      exact headroom a s.money r hd hp eq c (by rw [lg_bin]; norm_num; linarith)
        (by rw [lg_bin]; norm_num; linarith) (by rw [lg_bin]; norm_num; linarith)

theorem second_limits (lo : 11400 ≤ k) (hi : k ≤ 168781724)
    (nd : 61181 ≤ lg n) (dv : q ∣ 3^8)
    (r : Restriction (2^88) k q n 30200 μ) :
    Limits (2^88) k (2^17) (2^18) 3 (3^8) cut3 μ := by
  obtain ⟨a,b⟩ := smallCap lo hi nd dv r
  have s := smallSetting lo hi nd dv
  refine ⟨a.constant,?_⟩
  intro d hd live
  have size := b d hd live
  obtain ⟨p,j,hp,eq,_⟩ := a.prime hd live
  refine ⟨size,p,j,hp,eq,?_,?_⟩
  · rintro rfl
    exact special_3 a hi r nd hd eq live
  · intro ne
    have exc := away (by decide : Nat.Prime 3) ne hp eq dv
    have h : (k:ℝ) ≤ 168781724 := by exact_mod_cast hi
    refine ⟨internal a r s (by norm_num) hd hp eq size exc ?_,?_⟩
    · rw [lg_bin]; norm_num; linarith
    · intro h2 g
      have c := every3 hp h2 ne g
      rw [← eq] at c
      exact headroom a s.money r hd hp eq c (by rw [lg_bin]; norm_num; linarith)
        (by rw [lg_bin]; norm_num; linarith) (by rw [lg_bin]; norm_num; linarith)

end
end Shortest.Frequency
