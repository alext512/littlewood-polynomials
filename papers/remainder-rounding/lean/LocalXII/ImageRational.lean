import LocalXII.ImageD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost
abbrev Source (G : ℤ[X]) := ℕ → Fin G.natDegree → ℚ

def real (r : Source G) (b : ℕ) : Vec G := fun i => r b i
def denominator (r : Source G) (b : ℕ) := univ.lcm fun i => (r b i).den

variable {a q u : ℕ} {r' : Source G} {δ : ℝ} {Q : Query} {F : DetZ}

theorem den_pos (r : Source G) (b : ℕ) : 0 < denominator r b := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,denominator,Finset.lcm_eq_zero_iff]
  rintro ⟨i,-,e⟩
  exact (r b i).den_nz e

theorem den_clear (r : Source G) (b : ℕ) (i : Fin G.natDegree) :
    Whole (denominator r b) (real r b i) := by
  have h : (r b i).den ∣ denominator r b := Finset.dvd_lcm (mem_univ i)
  obtain ⟨v,hv⟩ := h
  have w : Whole (r b i).den (real r b i) := by
    refine ⟨(r b i).num,?_⟩
    rw [real,mul_comm]
    exact_mod_cast (Rat.mul_den_eq_num (r b i)).symm
  rw [hv]
  exact w.offset v

theorem den_size (h : SignReserve.Short u (real r' b)) : denominator r' b ≤ 2^u := by
  obtain ⟨t,nt,ht,mul⟩ := h
  have dvd : denominator r' b ∣ t.natAbs := by
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨z,-,hz⟩ := mul i
    have eq : r' b i = Rat.divInt z t := by
      apply Rat.cast_injective (α:=ℝ)
      rw [Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
      exact (eq_div_iff (by exact_mod_cast nt : (t:ℝ) ≠ 0)).mpr hz.symm
    rw [eq]
    simpa using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z t)
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr nt) dvd).trans ?_
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

def run (Q : Query) (F : DetZ) (h : G.Monic) (m : ℕ → ℕ) (L : ℤ[X]) (d n D a q : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) (r : Source G) :=
  site Q F h m L d n D a q (denominator r n) mode T (real r)

theorem run_eq (cq : ExactQuery Q) (f : ExactDet F) (hp : G.Monic) (v : Valid G n D)
    (ps : 0 < δ) (h : Full.Form a q u δ)
    (sm : LeanBook D (Direct.planner G m n D mode T (real r' n)).logs) (L : ℤ[X]) (d : ℕ) :
    run Q F hp m L d n D a q mode T r' = Direct.localWord m L G d n D δ mode T (real r') :=
  site_eq cq f hp v (den_pos _ _) (den_clear _ _) ps h sm _ _

end Reader

end
end LocalXII
