import LocalXII.ReadD
import LocalXII.Bills

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Backend Circuit
variable {n d k D w r s b t u v a q i : ℕ} {e : Entry} {l : Book} {x y : Data} {mode : Option ℤ}
    {L G T P : ℤ[X]} {A δ : ℝ} {oracle : ℕ → Vec G} {m : ℕ → ℕ} {U : ℕ → ℤ} {W : ℕ → ℝ}
def PairLedger (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) (c : ℕ) :=
  let J := Direct.normal L
  let G := greatest J J.natDegree
  let w := Direct.width J.natDegree (1/2)
  let D := max (D₀ k) L.natDegree
  let x := initialBook n k mode
  let y := finalBook G n k D mode
  let oracle := feedback G n k mode x
  hand n k mode L ∧ Result n k mode (signAt n k mode L) ∧
  Measured (D₀ k) n (initialBits n k) (shiftBits (D₀ k) n) mode x ∧
  Measured D n (laterBits D n k) (shiftBits (D₀ k) n + shiftBits D n) mode y ∧
  work (D₀ k) n (layers (D₀ k) (Spec.b n k)).natDegree 3 x.logs ≤ page (D₀ k) n 3 ∧
  work D n (joint (heavy (K k)) G D).natDegree 2 y.logs ≤ page D n 2 ∧
  (∀ j ≤ n, SignReserve.Short (lastBits n k D) (Schedule.update G mode y n D j (oracle j))) ∧
  Usage J G J.natDegree w n D mode y oracle ∧
  ∀ i < n,
    Port (localBits D n (max (laterBits D n k+3+mapBits D n) (lastBits n k D)))
      (toR (terminal G mode n D w i y oracle)) ∧
    twoStages L.natDegree k n J.natDegree (block w n i mode) ≤ c

def Universal (c : ℕ) :=
  ∀ d k n t l : ℕ, k ≤ d → 0 < t → t ≤ d → l ≤ 2*Direct.width t (1/2) →
    twoStages d k n t l ≤ (d + digits n + 2)^c

theorem pair_proof {c : ℕ} (limit : Universal c) (hk : 0 < k) (r : Relation L (k+1))
    (p : hand n k mode L) (a : Accounted n k mode L)
    (len : 100*(max (D₀ k) L.natDegree)^7 ≤ n) :
    PairLedger n k mode L ((L.natDegree + digits n + 2)^c) := by
  let D := max (D₀ k) L.natDegree
  have high : L.natDegree ≤ D := le_max_right _ _
  have low : 100*(D₀ k)^7 ≤ n :=
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (le_max_left _ _) 7)).trans len
  have short : (layers (D₀ k) (Spec.b n k)).natDegree ≤ D₀ k := by
    have d := (common_layers (D₀ k) (Spec.b n k) (heavy (K k))).output
    rw [shield_shared n hk] at d
    exact (natDegree_le_of_dvd d (layers_monic _ _).ne_zero).trans (shield_size hk)
  unfold hand at p
  dsimp only at p
  have second := (signed_circles p.normalized p.divisor (p.degree.trans high) (heavy (K k))).2.size
  obtain ⟨rx,ry,z⟩ := a.1.2 _ _ _ _ _ _ p
  obtain ⟨x,y,upd,calls,port⟩ := a.2 _ _ _ _ _ _ p
  have f := measured rx x low
  have g := measured ry y len
  exact ⟨p,z,f,g,f.work short _,g.work second _,upd,calls,
    fun i hi => ⟨port i,limit _ _ _ _ _ ((Nat.le_succ k).trans (length_min r))
      p.normalized.pos p.degree (block_le calls hi)⟩⟩

set_option exponentiation.threshold 5000 in
theorem pair_scaled {c : ℕ} (limit : Universal c) (hk : 0 < k) (cond : k < Spec.T n)
    (ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) (second : (2*L.natDegree)^100 ≤ n) :
    PairLedger n k mode L ((L.natDegree + digits n + 2)^c) := by
  apply pair_proof limit hk ord (hand_scaled hk cond ord sg first)
    (operate_budget hk cond ord sg first second)
  have f := (large_first hk first).2
  let D := max (D₀ k) L.natDegree
  have high : (2*D)^100 ≤ n := by
    unfold D
    rcases max_choice (D₀ k) L.natDegree with h|h
    · simpa only [h]
    · simpa only [h]
  have pos : 0 < D := (by decide : 0 < 2).trans_le ((D₀_two hk).trans (le_max_left _ _))
  rw [mul_pow] at high
  exact (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
    (Nat.pow_le_pow_right pos (by decide : 7 ≤ 100))).trans high

set_option exponentiation.threshold 5000 in
theorem two_bound :
    ∃ c : ℕ, ∀ {n k : ℕ} {mode : Option ℤ} {L : ℤ[X]},
      0 < k → k < Spec.T n → Relation L (k+1) → RightSign mode k →
      required k L.natDegree n ≤ n →
      PairLedger n k mode L ((L.natDegree + digits n + 2)^c) := by
  obtain ⟨c,p⟩ := double_uniform
  refine ⟨c,?_⟩
  intro n k mode L hk cond rel sg long
  obtain ⟨len,deg⟩ := max_le_iff.mp long
  have d := (Nat.succ_pos k).trans_le (length_min rel)
  have lower : (2*L.natDegree)^4716 ≤ n := by exact_mod_cast deg
  have h : 0 < 2*L.natDegree := by omega
  exact pair_scaled p hk cond rel sg (inflate (a:=2100) hk len)
    ((Nat.pow_le_pow_right h (by decide : 100 ≤ 4716)).trans lower)

end Resources

end
end LocalXII
