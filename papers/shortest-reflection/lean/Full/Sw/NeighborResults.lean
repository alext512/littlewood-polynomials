import Sw.NeighborSchedules

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

theorem paper_23_24 (g : Grid (2^62) k 1 n 30400 a μ)
    (lo : 0 < k) (hi : k ≤ 168781724) (len : 2^61181 ≤ n)
    (hd : d ∈ orders (2^62)) (ne : base k 1 d < μ d) :
    Target (2^62) n d μ 21000 20900 42300 := by
  have t := small_range g lo hi len
  have z : d ≠ 1 := by
    rintro rfl
    simp [base,t.fixed] at ne
  obtain ⟨_,p,j,hp,eq,_⟩ :=
    t.test d (mem_erase.mpr ⟨z,hd⟩) (Nat.zero_lt_of_lt ne)
  have f := LogTest.precise_two
  apply g.rate hd hp eq ne len <;> push_cast <;> linarith only [f.1,f.2]

theorem paper_77_78 (g : Grid (2^88) k q n 2851000 a μ)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (len : 2^5703028 ≤ n)
    (dv : q ∣ 31^4) (hd : d ∈ orders (2^88)) (ne : base k q d < μ d) :
    Target (2^88) n d μ 1976000 1970000 3952000 := by
  have t := first_limits lo hi (by simpa only [Nat.cast_ofNat] using binary_min len) dv g.rule
  have z : d ≠ 1 := by
    rintro rfl
    simp [base,t.fixed] at ne
  obtain ⟨_,p,j,hp,eq,_⟩ :=
    t.test d (mem_erase.mpr ⟨z,hd⟩) (Nat.zero_lt_of_lt ne)
  have f := LogTest.precise_two
  apply g.rate hd hp eq ne len <;> push_cast <;> linarith only [f.1,f.2]

open Real

theorem paper_25_26 (g : Grid (2^62) k 1 n 30400 a μ)
    (lo : 0 < k) (hi : k ≤ 168781724) (len : 2^61181 ≤ n)
    (hd : d ∈ band (2^62)) (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    v μ d ≤ (168781724*log p+215*352000)/20900 ∧
    v μ d ≤ k*log p / (20900-215) ∧ k*log p/(20900-215) < 8200*log p := by
  have b := (mem_band.mp hd).2
  have t := paper_26 lo hi (by simpa only [Nat.cast_ofNat] using binary_min len)
    (small_rules g) (mem_band.mpr ⟨(mem_band.mp hd).1,b.trans (by decide)⟩) hp eq
  have u := upper_log (show p ≤ 2^62 from
    (by rw [eq] at b; exact (Nat.le_self_pow (by omega) _).trans b))
  simp only [widen,if_pos b,Nat.cast_ofNat] at t u
  have hk : (k:ℝ) ≤ 168781724 := by exact_mod_cast hi
  unfold v
  constructor
  · linarith only [t.1,u,LogTest.precise_two.2,
      mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg p)]
  rw [show (20900:ℝ)-215=20685 by norm_num]
  exact t

end Neighbor

end
end Shortest.Frequency
