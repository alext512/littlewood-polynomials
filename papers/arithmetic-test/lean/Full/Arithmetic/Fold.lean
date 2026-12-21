import Arithmetic.Readout

/-! Folding at the requested order. The sign of the table polynomial
changes on adding one root at one, but the sign of the word never changes. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {b n k i : ℕ} {R : Type} [CommRing R] {w u : ℕ → R}

def Reflects (n k : ℕ) (u : ℕ → R) : Prop :=
  ∀ i < n, u (n-1-i) = (-1:R)^k * u i

theorem reflects_iff (u : ℕ → ℤ) : Reflects n k u ↔ Mirror n k u := Iff.rfl

theorem Reflects.cast {u : ℕ → ℤ} (h : Reflects n k u) :
    Reflects n k (fun j => (u j:ℝ)) := by
  intro i hi
  simp only [h _ hi,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem reflects_half (h : ∀ i < b, u (b+b-1-i) = (-1:R)^k * u i) :
    Reflects (b+b) k u := by
  intro i hi
  by_cases he : i < b
  · exact h i he
  have hh := h (b+b-1-i) (by omega)
  rw [show b+b-1-(b+b-1-i)=i by omega] at hh
  rw [hh,← mul_assoc,sign_sq,one_mul]

def joinHalf (k : ℕ) (v : Fin b → R) (j : ℕ) :=
  if h : j < b then v ⟨j,h⟩ else (-1:R)^k * Fourier.extendTo v (b+b-1-j)

@[simp] theorem join_first (k : ℕ) (v : Fin b → R) (i : Fin b) :
    joinHalf k v i = v i := dif_pos i.isLt

theorem join_reflects (k : ℕ) (v : Fin b → R) : Reflects (b+b) k (joinHalf k v) := by
  apply reflects_half
  intro i hi
  rw [joinHalf,dif_neg (by omega),show b+b-1-(b+b-1-i) = i by omega,
    joinHalf,dif_pos hi,Fourier.extendTo,dif_pos hi]

theorem sum_halves (b : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b+b), f i = ∑ i : Fin b, (f i + f (b+b-1-i)) := by
  rw [sum_range_add,sum_add_distrib,Fin.sum_univ_eq_sum_range f]
  congr 1
  rw [← sum_range_reflect (fun j => f (b+j)),Fin.sum_univ_eq_sum_range
    (fun j => f (b+b-1-j))]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [show b + (b-1-i) = b+b-1-i by omega]

theorem sum_reflects (hw : Reflects (b+b) k w) (hu : Reflects (b+b) k u) :
    ∑ j ∈ range (b+b), w j * u j = 2 * ∑ j : Fin b, w j * u j := by
  rw [sum_halves,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hw _ (by omega),hu _ (by omega),mul_mul_mul_comm,sign_sq,one_mul,two_mul]

theorem sum_join_sq (k : ℕ) (v : Fin b → R) :
    ∑ j ∈ range (b+b), (joinHalf k v j)^2 = 2 * ∑ j, (v j)^2 := by
  simpa only [sq,join_first] using sum_reflects (join_reflects k v) (join_reflects k v)

namespace Fourier
open Biased

def twist (k : ℕ) (t : Bool) : Bool := if (-1:ℤ)^k = 1 then t else !t

theorem sign_twist (k : ℕ) (t : Bool) : sign (twist k t) = (-1:ℤ)^k * sign t := by
  rcases neg_one_pow_eq_or ℤ k with h|h <;> cases t <;> simp [sign,twist,h]

def paired (k : ℕ) (f : Bits b) : Bits (b+b) :=
  fun i => if h : i.val < b then f ⟨_,h⟩ else twist k (f ⟨b+b-1-i.val,by omega⟩)

theorem paired_inj (k : ℕ) : Function.Injective (paired (b := b) k) := by
  intro f g h
  funext i
  have := congrFun h (Fin.castAdd b i)
  simpa [paired] using this

theorem paired_sign (k : ℕ) (f : Bits b) (i : Fin b) :
    signs (paired k f) i = sign (f i) := by
  simp [signs,paired,sign,show i.val < b+b by omega]

theorem paired_reflects (k : ℕ) (f : Bits b) : Mirror (b+b) k (signs (paired k f)) := by
  apply (reflects_iff _).mp
  apply reflects_half
  intro i hi
  rw [show signs (paired k f) i = sign (f ⟨i,hi⟩) from paired_sign k f ⟨i,hi⟩,
    ← sign_twist]
  simp [signs,paired,sign,show b+b-1-i < b+b by omega,show ¬ b+b-1-i < b by omega,
    show b+b-1-(b+b-1-i)=i by omega]

def foldTable (b k : ℕ) (P : ℤ[X]) : Table b P.natDegree :=
  fun j t => coord P j t + (-1:ℤ)^k * coord P (b+b-1-j) t

variable {H P : ℤ[X]} {f : Bits b}

theorem target_fold (P : ℤ[X]) (u : ℕ → ℤ) (hu : Mirror (b+b) k u) (i : Fin P.natDegree) :
    target (foldTable b k P) (restrictTo b u) i =
      target (plain (b+b) P) (restrictTo (b+b) u) i := by
  rw [target,target]
  change _ = ∑ j : Fin (b+b), u j * coord P j i
  rw [Fin.sum_univ_eq_sum_range (fun j => u j * coord P j i),sum_halves]
  apply sum_congr rfl
  intro j _
  rw [hu _ (by omega),restrictTo,foldTable]
  ring

theorem output_fold (P : ℤ[X]) (k : ℕ) (f : Bits b) (i : Fin P.natDegree) :
    output (foldTable b k P) f i = output (plain (b+b) P) (paired k f) i := by
  have e := target_fold P _ (paired_reflects k f) i
  simpa [target,restrictTo,output,paired_sign,signs,sign,show ∀ j : Fin b, j.val < b+b by
    intro; omega,paired] using e

theorem Hit.fold_dvd (hp : P.Monic) (hH : H.natDegree < b+b)
    (hs : Mirror (b+b) k H.coeff)
    (h : Hit (foldTable b k P) (restrictTo b H.coeff) f) :
    P ∣ Obstruction.polynomial (b+b) (signs (paired k f)) - H := by
  apply Hit.dvd hp hH
  intro i
  rw [← output_fold,← target_fold P H.coeff hs]
  exact h i

end Fourier
end
end Arithmetic
