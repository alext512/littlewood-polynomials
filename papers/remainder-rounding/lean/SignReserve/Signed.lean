import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Polynomial Finset

namespace SignReserve

/-- All input conditions on the one supplied relation. -/
structure Signed (L : ℤ[X]) (d : ℕ) : Prop where
  pos : 0 < d
  degree : L.natDegree = d
  constant : L.coeff 0 = 1
  endzero : L.eval 1 = 0
  small : ∀ i, L.coeff i = 0 ∨ L.coeff i = 1 ∨ L.coeff i = -1

/-- Ordinary monic greatest common divisor by its universal property. -/
structure GcdOf (L : ℤ[X]) (d : ℕ) (G : ℤ[X]) : Prop where
  monic : G.Monic
  divides : ∀ i < d+1, G ∣ expand ℤ (i+1) L
  greatest : ∀ H : ℤ[X], (∀ i < d+1, H ∣ expand ℤ (i+1) L) → H ∣ G

def lifts (K : Type) [Ring K] (P : ℤ[X]) : K[X] := P.map (algebraMap ℤ K)

def Comb {K : Type} [Field K] (L : K[X]) (d : ℕ) (P : K[X]) : Prop :=
  ∃ A : ℕ → K[X], P = ∑ i ∈ range (d+1), A i * expand K (i+1) L

section Bezout
variable {K : Type} [Field K] {L P Q : K[X]} {d : ℕ}

theorem generator {i : ℕ} (hi : i < d+1) : Comb L d (expand K (i+1) L) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  simp [ite_mul, hi]

theorem Comb.mul (h : Comb L d P) (B : K[X]) : Comb L d (B * P) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨fun i => B*a i, by simp only [Finset.mul_sum,mul_assoc]⟩

theorem Comb.sub (h : Comb L d P) (k : Comb L d Q) : Comb L d (P-Q) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨fun i => a i - b i, by simp only [sub_mul,sum_sub_distrib]⟩

theorem Comb.normalize (h : Comb L d P) (nz : P ≠ 0) :
    ∃ B, Comb L d B ∧ B.Monic ∧ B.natDegree = P.natDegree :=
  ⟨P * C P.leadingCoeff⁻¹, by rw [mul_comm]; exact h.mul _,
    monic_mul_leadingCoeff_inv nz, by
      rw [mul_comm,natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr nz))]⟩

theorem minimal (h : L ≠ 0) (d : ℕ) :
    ∃ P, Comb L d P ∧ P.Monic ∧ ∀ i < d+1, P ∣ expand K (i+1) L := by
  classical
  let good := fun n => ∃ P, Comb L d P ∧ P.Monic ∧ P.natDegree = n
  have someG : ∃ n, good n := by
    have hl : Comb L d L := by simpa using
      (generator (L:=L) (d:=d) (i:=0) (Nat.succ_pos d))
    exact ⟨_,hl.normalize h⟩
  obtain ⟨P,c,m,hp⟩ := Nat.find_spec someG
  refine ⟨P,c,m,fun i hi => (modByMonic_eq_zero_iff_dvd m).mp ?_⟩
  let F := expand K (i+1) L
  have hr : Comb L d (F %ₘ P) := by
    rw [modByMonic_eq_sub_mul_div F m,mul_comm P]
    exact (generator hi).sub (c.mul _)
  by_contra ne
  have lower := Nat.find_min' someG (m := (F %ₘ P).natDegree) (hr.normalize ne)
  have upper := natDegree_lt_natDegree ne (degree_modByMonic_lt F m)
  exact not_lt_of_ge lower (lt_of_lt_of_eq upper hp)

end Bezout

variable {L G : ℤ[X]} {d : ℕ}

theorem Signed.ne (h : Signed L d) : L ≠ 0 := by
  intro z
  have c := h.constant
  simp [z] at c

theorem Signed.top (h : Signed L d) : L.leadingCoeff = 1 ∨ L.leadingCoeff = -1 := by
  simpa only [coeff_natDegree,or_iff_right (leadingCoeff_ne_zero.mpr h.ne)] using
    h.small L.natDegree

theorem Signed.orient (h : Signed L d) : ∃ P : ℤ[X], P.Monic ∧ L ∣ P := by
  rcases h.top with hp|hp
  · exact ⟨L,hp,dvd_refl _⟩
  · exact ⟨-L,by rw [Monic,leadingCoeff_neg,hp,neg_neg],dvd_neg.mpr (dvd_refl L)⟩

theorem lifts_ne (K : Type) [Field K] [CharZero K] (h : L ≠ 0) : lifts K L ≠ 0 :=
  (Polynomial.map_ne_zero_iff (f := algebraMap ℤ K) (Int.cast_injective (α:=K))).mpr h

/-- An integral common divisor and a rational certificate for its maximality. -/
theorem Signed.certificate (h : Signed L d) :
    ∃ G : ℤ[X], G.Monic ∧ (∀ i < d+1, G ∣ expand ℤ (i+1) L) ∧
      Comb (lifts ℚ L) d (lifts ℚ G) := by
  obtain ⟨g,c,m,div⟩ := minimal (lifts_ne ℚ h.ne) d
  have first : g ∣ lifts ℚ L := by simpa using div 0 (Nat.succ_pos d)
  obtain ⟨P,p,lp⟩ := h.orient
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨G,eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ p
    (first.trans (Polynomial.map_dvd (algebraMap ℤ ℚ) lp))
  rw [m.leadingCoeff,C_1,mul_one] at eq
  have mon : G.Monic :=
    monic_of_injective (f:=algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) (eq.symm ▸ m)
  refine ⟨G,mon,fun i hi => ?_,by unfold lifts; rw [eq]; exact c⟩
  rw [← map_dvd_map (algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) mon,eq,map_expand]
  exact div i hi

end SignReserve
