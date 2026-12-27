import LocalXII.AllRows

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Input
variable {U V J : ℤ[X]} {a : Data}
theorem simple_seed (n : ℕ) (mode : Option ℤ) : Bits 0 (seed n mode) := by
  rw [bits_iff]
  intro i
  rw [seed,Compression.site]
  split <;> norm_num

theorem blank_size (hn : 0 < n) (n0 : ∀ σ, mode = some σ → Bit σ) :
    (blank n mode).natDegree < n ∧ Bits 1 (blank n mode) := by
  refine ⟨mix_deg ?_ _,(simple_seed n mode).mix n n0⟩
  unfold seed
  apply lt_of_le_of_lt (word_degree (extent n mode) _) ?_
  have := extent_le n mode
  omega

theorem head_size (hn : 0 < n) (n0 : ∀ σ, mode = some σ → Bit σ)
    (low : V.natDegree < n) (hv : Bits b V) :
    (blank n mode + mix n V mode).natDegree < n ∧
      Bits (b+2) (blank n mode + mix n V mode) := by
  have t := blank_size hn n0
  exact ⟨(natDegree_add_le _ _).trans_lt (max_lt t.1 (mix_deg low mode)),
    (t.2.mono (by omega : 1 ≤ b+1)).add (hv.mix n n0)⟩

theorem cheap_debt (d : Decision P T n mode V U) (hp : Circle D P)
    (n0 : ∀ σ, mode = some σ → Bit σ) (low : D < n)
    (size : T.natDegree ≤ n) (h : Bits b T) :
    Bits (b+4+mapBits D n) U := by
  have v : Bits 0 V := bits_iff.mpr fun i => by rcases d.digits.2 i with e|e <;> simp [e]
  have fit : (2*V).natDegree < n := natDegree_mul_le.trans_lt (by
    rw [natDegree_ofNat,zero_add]; exact (d.digits.1.small.trans hp.size).trans_lt low)
  have bd := head_size (by omega) n0 fit v.twice
  have cost := ((h.mono (show b ≤ b+3 by omega)).sub (bd.2.mono (by omega))).rem hp
    ((natDegree_sub_le _ _).trans (max_le size bd.1.le))
  change Bits (b+4+mapBits D n) (debt P T n mode V) at cost
  rw [d.quotient,bits_iff] at cost
  rw [bits_iff]
  intro i
  specialize cost i
  rw [show (4:ℤ[X]) = C 4 by rw [map_ofNat],coeff_C_mul,abs_mul] at cost
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℤ) ≤ |4|)).trans cost

end Cost

end
end LocalXII
