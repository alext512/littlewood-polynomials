import LocalXII.BillD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Spec
variable {k w : ℕ} {x y : Data} {J : ℤ[X]}
def lastBits (n k D : ℕ) :=
  max (interim D n k) (laterBits D n k + mapBits D n)+1+(shiftBits (D₀ k) n + shiftBits D n)

def Accounted (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) :=
  Executable n k mode L ∧
  ∀ J G q w x y, Setup n k mode L J G q w x y →
    let D := max (D₀ k) L.natDegree
    let a := totalDiv (D₀ k) n x.logs
    let b := totalDiv D n y.logs
    let step := feedback G n k mode x
    StoredQ (D₀ k) n mode x (initialBits n k) (shiftBits (D₀ k) n) a ∧
    StoredQ D n mode y (laterBits D n k) (shiftBits (D₀ k) n + shiftBits D n) (a*b) ∧
    (∀ j ≤ n, SignReserve.Short (lastBits n k D) (Schedule.update G mode y n D j (step j))) ∧
    Backend.Usage J G J.natDegree w n D mode y step ∧
    ∀ i, Port (localBits D n (max (laterBits D n k+3+mapBits D n) (lastBits n k D)))
      (toR (terminal G mode n D w i y step))

theorem operate_budget (hk : 0 < k) (cond : k < Spec.T n)
    (ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) (second : (2*L.natDegree)^100 ≤ n) :
    Accounted n k mode L := by
  obtain ⟨_,depth⟩ := large_first hk first
  let D := max (D₀ k) L.natDegree
  have two := D₀_two hk
  have a : D₀ k ≤ D := le_max_left _ _
  have j : L.natDegree ≤ D := le_max_right _ _
  have high : (2*D)^100 ≤ n := by
    unfold D
    rcases max_choice (D₀ k) L.natDegree with h|h
    · simpa only [h]
    · simpa only [h]

  have len : 100*D^7 ≤ n := by
    rw [mul_pow] at high
    exact (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
      (Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 7 ≤ 100))).trans high
  have act := operate hk cond ord sg first second
  refine ⟨act,fun J G q w x y plan => ?_⟩
  obtain ⟨sm,lg,_⟩ := act.2 _ _ _ _ _ _ plan
  obtain ⟨b,c,r⟩ := E_budget hk plan sg sm lg len
  refine ⟨b,c,r,Backend.all_sites hk cond ord sg first second _ _ _ _ _ _ plan,fun i => ?_⟩
  exact endpoints plan.normalized plan.divisor (plan.degree.trans j) lg len c (valid sg)
    (fun _ _ => r _ ((cut_le _ _ _).trans (Input.extent_le _ _)))

set_option exponentiation.threshold 5000 in
theorem budget_five (hk : 0 < k) (cond : k < Spec.T n)
    (rel : Relation L (k+1)) (sg : RightSign mode k) (long : required k L.natDegree n ≤ n) :
    Accounted n k mode L := by
  obtain ⟨len,deg⟩ := max_le_iff.mp long
  have d := (Nat.succ_pos k).trans_le (length_min rel)
  have lower : (2*L.natDegree)^4716 ≤ n := by exact_mod_cast deg
  have h : 0 < 2*L.natDegree := by omega
  exact operate_budget hk cond rel sg (inflate (a:=2100) hk len)
    ((Nat.pow_le_pow_right h (by decide : 100 ≤ 4716)).trans lower)

end Cost

end
end LocalXII
