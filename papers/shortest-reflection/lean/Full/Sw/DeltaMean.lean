import Sw.DeltaPhysical

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem site_real (n : ℕ) (A : ℤ[X]) (v : Tag) (b i : ℕ) :
    conj (atSite n A v b i) = atSite n A v b i := by
  simp only [atSite,Fibers.integral,Fibers.project,Fibers.avg,map_sub,map_sum,map_div₀,
    map_intCast,map_natCast]

theorem signed_permutation (hp : Nat.Prime v.1) (l : A.natDegree < n)
    (lo : factor v^b ∣ A) (hi : i < idx v) (gi : i < n) (r : ℕ) :
    atSite n (flipAt (n-1) r A) v b i =
      (-1:ℂ)^r*(-1:ℂ)^b*atSite n A v b ((n-1-i)%idx v) := by
  rw [flip_readout hp l lo hi gi,site_real]

theorem site_mean (hp : Nat.Prime v.1) (l : A.natDegree < n)
    (h : F.natDegree < n) (lo : factor v^b ∣ A) (hi : i < idx v) (gi : i < n)
    (e : C (2:ℤ)*F = A+flipAt (n-1) r A) :
    2*atSite n F v b i = atSite n A v b i +
      (-1:ℂ)^r*(-1:ℂ)^b*atSite n A v b ((n-1-i)%idx v) := by
  have f : (flipAt (n-1) r A).natDegree < n := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C,zero_add]
    exact lt_of_le_of_lt (mirror_len (Nat.le_sub_one_of_lt l)) (by omega)
  rw [←signed_permutation hp l lo hi gi,site_sum hp h hi,site_sum hp l hi,site_sum hp f hi,
    ←mul_div_assoc,←add_div,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have eq := congrArg (fun B => value B b z) e
  dsimp only at eq
  rw [val_sum,val_scale,Int.cast_ofNat] at eq
  rw [←mul_assoc,eq,add_mul]

theorem site_price (hp : Nat.Prime v.1) (l : A.natDegree < n)
    (h : F.natDegree < n) (lo : factor v^b ∣ A) (fit : idx v ≤ n)
    (e : C (2:ℤ)*F = A+flipAt (n-1) r A) (hi : i < idx v)
    {q : ℝ} (a : ∀ j < idx v, ‖atSite n A v b j‖ ≤ q) :
    ‖atSite n F v b i‖ ≤ q := by
  have z := site_mean hp l h lo hi (hi.trans_le fit) e
  have g := le_trans (le_of_eq (congrArg norm z)) (norm_add_le ..)
  rw [norm_mul,Complex.norm_ofNat,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg,
    norm_one,one_pow,one_pow,mul_one,one_mul] at g
  linarith [a _ hi,a _ (Nat.mod_lt (n-1-i) (Nat.zero_lt_of_lt hi))]

end Adjustments

end
end Shortest.Frequency
