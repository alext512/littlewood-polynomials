import Residues.Transfer
import Mathlib.Algebra.GeomSum

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] {z : K} {J q : ℕ}

theorem phase_table (hq : 0 < q) (e : z^q = 1) :
    (fun j : ℤ => z^j) = table q (fun k => z^k) := by
  have nz : z ≠ 0 := by
    intro ez
    rw [ez,zero_pow hq.ne'] at e
    exact zero_ne_one e
  funext j
  have h : (j % (q:ℤ)) ≡ j [ZMOD (q:ℤ)] := Int.emod_emod _ _
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have eq : j = j%q + (q:ℤ)*k := by omega
  change z^j = z^(res q j)
  calc
    _ = z^(j%q+(q:ℤ)*k) := congrArg (fun t : ℤ => z^t) eq
    _ = z^(j%q) := by
      rw [zpow_add₀ nz,zpow_mul,zpow_natCast,e,one_zpow,mul_one]
    _ = _ := by
      rw [← zpow_natCast z (res q j),res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem root_mean (e : z^q = 1) (nontrivial : z ≠ 1) :
    mean q (fun k => z^k) = 0 := by
  rw [mean,geom_sum_eq nontrivial,e,sub_self,zero_div,zero_div]

variable [CharZero K] {D R : Finset ℕ} {ms : List ℕ} {g : ℕ → ℕ → K}

theorem kept_phase (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : 0 < q) (hd : q ∣ J) (e : z^q = 1) (v l : Seq K) (S : K) :
    score (output J ms R g S v l) (fun j => z^j) = score v (fun j => z^j) := by
  rw [phase_table hq e]
  exact unchanged h sub cen (fixed_res hq hd (fun k => z^k)) v l S

theorem removed_phase (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (e : z^q = 1) (nontrivial : z ≠ 1)
    (v l : Seq K) (S : K) (N : ℕ) :
    score (output J ms R g S v l) (fun j => z^j) / N =
      if q ∈ R then ((mass l / N) / S) * mean q (fun k => g q k * z^k) else 0 := by
  rw [phase_table (h.primes q hq).pos e]
  exact normalized h sub cen hq v l S N (root_mean e nontrivial)

end
end Residues
