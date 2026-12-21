import Sw.Cap

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {k n q d t : ℕ} {μ : ℕ → ℕ}

theorem basics {p b L : ℕ} {M : ℝ} (hp : Nat.Prime p)
    (div : q ∣ p^b) (l : ((p^b:ℕ):ℝ) ≤ M*lg p) :
    ∀ i ∈ band L, i ∣ q → (i:ℝ) ≤ M*charge i := by
  intro i hi dv
  have v := dv.trans div
  have u : (i:ℝ) ≤ ((p^b:ℕ):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos b) v
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp v
  cases j with
  | zero => have := (mem_band.mp hi).1; simp at this
  | succ j => rw [charge_pow hp]; exact u.trans l

theorem largeSetting (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (dn : (5703028:ℝ) ≤ lg n) (dv : q ∣ 31^4) :
    Setting (2^88) k q n 2851000 2850000 725000 := by
  have l := lg_le (show 2^4 ≤ 31 by decide)
  rw [lg_bin] at l
  have a : (725000:ℝ) ≤ k := by exact_mod_cast lo
  have b : (k:ℝ) ≤ 1028812880431 := by exact_mod_cast hi
  refine ⟨?_,?_,by norm_num,a,basics (by decide : Nat.Prime 31) dv ?_,?_,?_,?_⟩ <;>
    (try rw [lg_bin]) <;> norm_num at l ⊢ <;> linarith only [dn,a,b,l]

theorem smallSetting (lo : 11400 ≤ k) (hi : k ≤ 168781724)
    (dn : (61181:ℝ) ≤ lg n) (dv : q ∣ 3^8) :
    Setting (2^88) k q n 30200 30000 11400 := by
  have l := lg_le (show 2 ≤ 3 by decide)
  rw [lg_two] at l
  have a : (11400:ℝ) ≤ k := by exact_mod_cast lo
  have b : (k:ℝ) ≤ 168781724 := by exact_mod_cast hi
  refine ⟨?_,?_,by norm_num,a,basics (by decide : Nat.Prime 3) dv ?_,?_,?_,?_⟩ <;>
    (try rw [lg_bin]) <;> norm_num at l ⊢ <;> linarith only [dn,a,b,l]

theorem largeCap (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (dn : (5703028:ℝ) ≤ lg n) (dv : q ∣ 31^4)
    (r : Restriction (2^88) k q n 2851000 μ) :
    Cap (2^88) k 725000 μ ∧ ∀ i ∈ band (2^88), 0 < μ i → i < 2^25 := by
  have a := constrain (largeSetting lo hi dn dv) r (by decide)
  exact ⟨a,fun _ h l => a.window (by norm_num) h l (by decide) (by rw [lg_bin]; norm_num)⟩

theorem smallCap (lo : 11400 ≤ k) (hi : k ≤ 168781724)
    (dn : (61181:ℝ) ≤ lg n) (dv : q ∣ 3^8)
    (r : Restriction (2^88) k q n 30200 μ) :
    Cap (2^88) k 11400 μ ∧ ∀ i ∈ band (2^88), 0 < μ i → i < 2^18 := by
  have a := constrain (smallSetting lo hi dn dv) r (by decide)
  exact ⟨a,fun _ h l => a.window (by norm_num) h l (by decide) (by rw [lg_bin]; norm_num)⟩

end
end Shortest.Frequency
