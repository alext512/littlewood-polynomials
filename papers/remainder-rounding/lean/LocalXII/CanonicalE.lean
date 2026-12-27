import LocalXII.CanonicalD
import LocalXII.BillE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

open Spec
def initialBook (n k : ℕ) (mode : Option ℤ) :=
  issue (layers (D₀ k) (b n k)) (layers (D₀ k) (heavy (K k)))
    mode (b n k) (heavy (K k)) n (D₀ k) 0 0

def finalBook (G : ℤ[X]) (n k D : ℕ) (mode : Option ℤ) :=
  let x := initialBook n k mode
  planner G (heavy (K k)) n D mode (secondData n k D mode x) (feedback G n k mode x n)

def hand (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) :=
  let J := normal L
  let G := greatest J J.natDegree
  let D := max (D₀ k) L.natDegree
  Setup n k mode L J G (firstPrime J.natDegree) (width J.natDegree (1/2))
    (initialBook n k mode) (finalBook G n k D mode)

set_option exponentiation.threshold 5000 in
theorem hand_scaled (hk : 0 < k) (cond : k < Spec.T n)
    (ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) :
    hand n k mode L := by
  obtain ⟨cap,depth⟩ := large_first hk first
  let D := max (D₀ k) L.natDegree
  have two := D₀_two hk
  have a : D₀ k ≤ D := le_max_left _ _
  have j : L.natDegree ≤ D := le_max_right _ _
  have pos : 0 < D₀ k := (by decide : 0 < 2).trans_le two
  have hn : 0 < n := (pow_pos (Nat.mul_pos (by decide) pos) _).trans_le depth
  have long : 100*(D₀ k)^7 ≤ n := by
    rw [mul_pow] at depth
    exact (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
      (Nat.pow_le_pow_right pos (by decide : 7 ≤ 100))).trans depth
  have z : 0 < Z n k := Real.exp_pos _
  have ft : 6*(D₀ k:ℝ)^42*Z n k ≤ n := le_trans (by gcongr; norm_num) cap
  have prices := first_offer hk ft
  have gap₀ : 48*(D₀ k:ℝ)^9*(Z n k*(D₀ k:ℝ)^3) ≤ n := by
    rw [show 48*(D₀ k:ℝ)^9*(Z n k*(D₀ k:ℝ)^3) = 48*(D₀ k:ℝ)^12*Z n k by ring]
    have le : (D₀ k:ℝ)^12 ≤ (D₀ k:ℝ)^42 :=
      pow_le_pow_right₀ (by exact_mod_cast pos) (by decide)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (48:ℝ) ≤ 100)
      le (by positivity) (by norm_num)) z.le).trans cap
  obtain ⟨shape,r,length,pr⟩ := normal_spec ord
  obtain ⟨-,-,-,ok,bnd⟩ := logWidth_spec r.pos (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have rc : ZeroPlan n k mode (initialBook n k mode) :=
    issue_spec (layers_monic _ _) (zero_plan hn hk cond sg)
  obtain ⟨_,p⟩ := zero_correct hn hk cond sg long prices gap₀ rc
  let G := greatest (normal L) (normal L).natDegree
  have f := follow hn hk p r (length.trans j) a G
  exact ⟨shape,r,length,pr,greatest_spec r,ok,bnd,rc,ready _ _ _ _ _ _ _ f⟩

set_option exponentiation.threshold 5000 in
theorem hand_spec (hk : 0 < k) (cond : k < Spec.T n)
    (rel : Relation L (k+1)) (sg : RightSign mode k) (long : required k L.natDegree n ≤ n) :
    hand n k mode L := by
  exact hand_scaled hk cond rel sg (inflate (a:=2100) hk (max_le_iff.mp long).1)

def signAt (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) : ℕ → ℤ :=
  let J := normal L
  let G := greatest J J.natDegree
  let D := max (D₀ k) L.natDegree
  oneSite J G n k J.natDegree (width J.natDegree (1/2)) D mode
    (initialBook n k mode) (finalBook G n k D mode)

theorem at_site (p : hand n k mode L) (h : Executable n k mode L) :
    Result n k mode (signAt n k mode L) :=
  (h.2 _ _ _ _ _ _ p).2.2

theorem computed (hk : 0 < k) (cond : k < Spec.T n)
    (rel : Relation L (k+1)) (sg : RightSign mode k) (long : required k L.natDegree n ≤ n) :
    Result n k mode (signAt n k mode L) :=
  at_site (hand_spec hk cond rel sg long) (stated hk cond rel sg long)

end Direct

end
end LocalXII
