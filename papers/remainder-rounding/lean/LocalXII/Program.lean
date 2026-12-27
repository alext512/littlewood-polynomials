import LocalXII.PrivateInput
import LocalXII.NoString

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open SignReserve Schedule Compression
variable {n k d D q w : ℕ} {mode : Option ℤ} {L G T₀ : ℤ[X]}
  {A δ : ℝ} {x y : Data}

structure Setup (n k : ℕ) (mode : Option ℤ) (L J G : ℤ[X]) (q w : ℕ) (x y : Data) : Prop where
  shape : ∃ i : ℕ, L = X^i*J ∨ L = -(X^i*J)
  normalized : Signed J J.natDegree
  degree : J.natDegree ≤ L.natDegree
  extra : (X-1:ℤ[X])^(k+1) ∣ J
  divisor : GcdOf J J.natDegree G
  sizes : Sizes J.natDegree q w (1/2)
  short : (w:ℝ) ≤ 4*(supportBase J.natDegree:ℝ)^80*logSlack (1/2)/(1/2)
  first : ZeroPlan n k mode x
  second : NextPlan G n k (max (D₀ k) L.natDegree) mode x y

def Executable (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) :=
  (∃ J G q w x y, Setup n k mode L J G q w x y) ∧
  ∀ J G q w x y, Setup n k mode L J G q w x y →
    Reduced n (D₀ k) x ∧ Reduced n (max (D₀ k) L.natDegree) y ∧
    Result n k mode (oneSite J G n k J.natDegree w (max (D₀ k) L.natDegree) mode x y)

theorem operate (hk : 0 < k) (cond : k < T n)
    (ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) (second : (2*L.natDegree)^100 ≤ n) :
    Executable n k mode L := by
  obtain ⟨cap,depth⟩ := large_first hk first
  let D := max (D₀ k) L.natDegree
  have two := D₀_two hk
  have a : D₀ k ≤ D := le_max_left _ _
  have j : L.natDegree ≤ D := le_max_right _ _
  have high : (2*D)^100 ≤ n := by
    unfold D
    rcases max_choice (D₀ k) L.natDegree with h|h
    · simpa only [h]
    · simpa only [h]
  obtain ⟨len,price⟩ := large_second (two.trans a) high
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
  constructor
  · obtain ⟨J,i,e,r,length,pr⟩ := ord.normal
    obtain ⟨G,gd,_⟩ := r.gcd
    obtain ⟨q,w,ok,bnd⟩ := sizes_exist r.pos (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    obtain ⟨x,rc⟩ := zero_plan hn hk cond sg
    obtain ⟨_,p⟩ := zero_correct hn hk cond sg long prices gap₀ rc
    obtain ⟨y,f⟩ := follow hn hk p r (length.trans j) a G
    exact ⟨J,G,q,w,x,y,⟨i,e⟩,r,length,pr,gd,ok,bnd,rc,f⟩
  intro J G q w x y rc
  obtain ⟨low,p⟩ := zero_correct hn hk cond sg long prices gap₀ rc.first
  exact ⟨low,deployed hk a p low long rc.normalized rc.divisor (rc.degree.trans j)
    rc.extra len price rc.sizes rc.short rc.second⟩

set_option exponentiation.threshold 5000 in
theorem stated (hk : 0 < k) (cond : k < T n)
    (rel : Relation L (k+1)) (sg : RightSign mode k) (long : required k L.natDegree n ≤ n) :
    Executable n k mode L := by
  obtain ⟨len,deg⟩ := max_le_iff.mp long
  have d := (Nat.succ_pos k).trans_le (length_min rel)
  have lower : (2*L.natDegree)^4716 ≤ n := by exact_mod_cast deg
  have h : 0 < 2*L.natDegree := by omega
  exact operate hk cond rel sg (inflate (a:=2100) hk len)
    ((Nat.pow_le_pow_right h (by decide : 100 ≤ 4716)).trans lower)

end Spec

end
end LocalXII
