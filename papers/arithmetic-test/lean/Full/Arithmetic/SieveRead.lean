import Arithmetic.Cut

/-! Read any fiber of the map z ↦ z^L out of the frozen signal.
All readouts have a common positive majorant. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

def envelope (m L : ℕ) (u : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range ((sieve m).natDegree+1), ‖(sieve m).coeff i‖ * ‖u (j+L*i)‖

def fiberSum (s : Finset ℕ) (Q : Amplitudes) (x : ℝ) (L j : ℕ) (z : ℂ) : ℂ :=
  ∑ w ∈ nodes s, (w^j * eval (x:ℂ) (Q w)) * (if w^L = z^L then 1 else 0)

variable {m k L : ℕ} {s t : Finset ℕ} {z : ℂ}

theorem Roster.fiber_identity (hs : Roster m k s) (hz : z ∈ nodes s)
    (Q : Amplitudes) (x : ℝ) (L j : ℕ) :
    fiberSum s Q x L j z =
      ∑ i ∈ range ((sieve m).natDegree+1),
        (sieve m).coeff i * signal s Q x (j+L*i) / (z^L)^i := by
  rw [fiberSum]
  simp only [signal,mul_sum,Finset.sum_div]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun w hw => ?_
  rw [← hs.sieve_value hz hw,eval_eq_sum_range (p := sieve m),mul_sum]
  exact sum_congr rfl fun i _ => by rw [div_pow,pow_add,pow_mul]; ring

theorem Roster.fiber_le (hs : Roster m k s) (hz : z ∈ nodes s)
    (Q : Amplitudes) (x : ℝ) (L j : ℕ) :
    ‖fiberSum s Q x L j z‖ ≤ envelope m L (signal s Q x) j := by
  rw [hs.fiber_identity hz]
  apply (norm_sum_le _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [norm_div,norm_mul,norm_pow,norm_pow,node_unit hz,one_pow,one_pow,div_one])

theorem one_node (s : Finset ℕ) : (1:ℂ) ∈ nodes s :=
  mem_nodes.mpr ⟨1,mem_insert_self _ _,Nat.one_pos,IsPrimitiveRoot.one⟩

theorem Cut.signal_le (hc : Cut s t L) (hs : Roster m k s)
    (Q : Amplitudes) (x : ℝ) (j : ℕ) :
    ‖signal t Q x j‖ ≤ envelope m L (signal s Q x) j := by
  have he : fiberSum s Q x L j 1 = signal t Q x j := by
    rw [fiberSum,signal,← sum_subset (nodes_mono hc.sub) (f := fun w =>
      (w^j * eval (x:ℂ) (Q w)) * (if w^L = (1:ℂ)^L then 1 else 0))]
    · exact sum_congr rfl fun w hw => by rw [hc.fixed hw,one_pow,if_pos rfl,mul_one]
    · intro w hw hn
      have hh := (hc.removed hw hn).2
      rw [one_pow,if_neg (mt orderOf_dvd_iff_pow_eq_one.mpr hh),mul_zero]
  rw [← he]
  exact hs.fiber_le (one_node s) _ _ _ _

theorem Cut.isolated_le (hc : Cut s t L) (hs : Roster m k s)
    (hz : z ∈ nodes s) (hn : z ∉ nodes t) (Q : Amplitudes) (x : ℝ) (j : ℕ) :
    ‖eval (x:ℂ) (Q z)‖ ≤ envelope m L (signal s Q x) j := by
  have he := hs.fiber_le hz Q x L j
  rw [fiberSum,sum_eq_single z] at he
  · simpa only [if_true,mul_one,norm_mul,norm_pow,node_unit hz,one_pow,one_mul] using he
  · exact fun w hw hne => by rw [if_neg (hc.distinct hz hn hw hne),mul_zero]
  · exact fun h => (h hz).elim

theorem sieve_mass (m : ℕ) :
    ∑ i ∈ range ((sieve m).natDegree+1), ‖(sieve m).coeff i‖ ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (sieve_control m).degree))
    (fun _ _ _ => norm_nonneg _)).trans (sieve_control m).mass

end
end Arithmetic
