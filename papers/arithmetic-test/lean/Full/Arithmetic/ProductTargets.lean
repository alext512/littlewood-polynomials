import Arithmetic.PairMoments
import Arithmetic.Cut
import Arithmetic.Coordinates

/-! Legendre data on a retained product factor through its arithmetic class.
The retained list need not contain all compulsory powers. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Polynomial
noncomputable section

def Approximation (m n k J : ℕ) (s : Finset ℕ) (G : ℤ[X]) (F : Profile) (E : ℝ) :=
  ∀ z i, Sampled m k s z i → ‖required m n k G z i - spectrum J F z i‖ ≤ E

variable {m n k J i d : ℕ} {s t : Finset ℕ} {G H : ℤ[X]} {F : Profile} {u : ℕ → ℝ}
  {E : ℝ} {z : ℂ}

theorem depth_le (m k d : ℕ) : Grid.depth m k k d ≤ k + 1 := by
  unfold Grid.depth
  split
  · omega
  · exact Nat.succ_le_succ (mult_le m k d)

theorem dropped_depth (hs : Roster m k s) (ht : Roster m k t) (hd : d ∈ s) (hd' : d ∉ t) :
    Grid.depth m k k d = 1 := by
  have hp := hs.primePow hd
  have h : mult m k d = 0 := Nat.eq_zero_of_not_pos fun e => hd' (ht.required d hp e)
  rw [Grid.depth,if_neg hp.ne_one,h,zero_add]

theorem class_moments (hs : Roster m k s) (ht : t ⊆ s)
    (hc : listPoly t ∣ G - H) (hi : Sampled m k t z i) :
    required m n k G z i = required m n k H z i := by
  obtain ⟨d,hd,hz,hi⟩ := hi
  have hp := hs.index (insert_subset_insert 1 ht hd)
  have he := hs.retained_factor ht (mem_nodes.mpr ⟨d,hd,hp,hz⟩)
  rw [← hz.eq_orderOf,← depth_eq hs.pos] at he
  have hh := Polynomial.map_dvd toC (he.trans (mul_dvd_mul_left (orderPoly m k) hc))
  rw [Polynomial.map_pow,map_cyclotomic,mul_sub,Polynomial.map_sub] at hh
  rw [required,required,datum,datum,L_degree]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h := (cycloC_pair hp _ _).mp hh z hz j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hi)
  rw [pair_sub,sub_eq_zero] at h
  rw [h]

theorem Approximation.change (hf : Approximation m n k J t G F E)
    (hs : Roster m k s) (ht : t ⊆ s) (hc : listPoly t ∣ G - H) :
    Approximation m n k J t H F E := by
  intro z i hi
  rw [← class_moments hs ht hc hi]
  exact hf z i hi

theorem fixed (h : ∀ d ∈ s, d ∣ J) (hd : d ∈ insert 1 s) (hz : z^d = 1) : z^J = 1 := by
  have hd' : d ∣ J := by
    rcases mem_insert.mp hd with e|e
    · rw [e]; exact one_dvd J
    · exact h d e
  obtain ⟨b,rfl⟩ := hd'
  rw [pow_mul,hz,one_pow]

theorem initial (hs : Roster m k s) (hJ : 0 < J) (hn : J ≤ n)
    (h : ∀ d ∈ s, d ∣ J) (hu : Realizes n (orderPoly m k) (listPoly s) G u)
    (hb : ∀ j < n, |u j| ≤ 1) :
    Approximation m n k J s G (toProduct n J u) (J * quadCost k / n) := by
  intro z i hi
  rw [← (normalized_realizes (hJ.trans_le hn) hs).mp hu z i hi]
  obtain ⟨d,hd,hz,hd'⟩ := hi
  exact toProduct_cost hJ hn hb (Nat.le_of_lt_succ (hd'.trans_le (depth_le m k d)))
    (fixed h hd hz.pow_eq_one) (hz.norm'_eq_one (hs.index hd).ne')

end
end Arithmetic.ContinuousTime
