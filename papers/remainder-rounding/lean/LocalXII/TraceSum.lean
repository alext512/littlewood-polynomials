import LocalXII.Signal

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

theorem primitive (p : 0 < s) : ∃ z : ℂ, IsPrimitiveRoot z s := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (primitiveRoots s ℂ).card by
    rw [Complex.card_primitiveRoots]; exact Nat.totient_pos.mpr p)
  exact ⟨z,(mem_primitiveRoots p).mp hz⟩

theorem rotate (p : 0 < s) (h : IsPrimitiveRoot z s) (i : ℕ) :
    z^i * (∑ w ∈ nthRootsFinset s (1:ℂ), w^i) =
      ∑ w ∈ nthRootsFinset s (1:ℂ), w^i := by
  rw [mul_sum]
  refine sum_bij' (fun w _ => z*w) (fun w _ => z⁻¹*w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_nthRootsFinset p,mul_pow,h.pow_eq_one,one_mul]
    exact (mem_nthRootsFinset p _).mp hw
  · intro w hw
    rw [mem_nthRootsFinset p,mul_pow,inv_pow,h.pow_eq_one,inv_one,one_mul]
    exact (mem_nthRootsFinset p _).mp hw
  · exact fun _ _ => inv_mul_cancel_left₀ (h.ne_zero p.ne') _
  · exact fun _ _ => mul_inv_cancel_left₀ (h.ne_zero p.ne') _
  · exact fun w _ => (mul_pow z w i).symm

def allTrace (s i : ℕ) : ℤ := if s ∣ i then s else 0

def raw (s i : ℕ) := ∑ z ∈ primitiveRoots s ℂ, z^i

theorem all_roots (p : 0 < s) (i : ℕ) :
    (∑ z ∈ nthRootsFinset s (1:ℂ), z^i) = allTrace s i := by
  obtain ⟨z,hz⟩ := primitive p
  by_cases h : s ∣ i
  · obtain ⟨k,rfl⟩ := h
    have eq (w : ℂ) (hw : w ∈ nthRootsFinset s (1:ℂ)) : w^(s*k) = 1 := by
      rw [pow_mul,(mem_nthRootsFinset p _).mp hw,one_pow]
    rw [sum_congr rfl eq,sum_const,hz.card_nthRootsFinset,allTrace,if_pos (dvd_mul_right _ _)]
    simp
  rw [allTrace,if_neg h,Int.cast_zero]
  have no : z^i - 1 ≠ 0 := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd _).mp h)
  exact (mul_eq_zero.mp (show (z^i-1)*(∑ w ∈ nthRootsFinset s (1:ℂ), w^i) = 0 by
    rw [sub_mul,one_mul,rotate p hz,sub_self])).resolve_left no

theorem split_trace (p : 0 < s) (i : ℕ) :
    raw s i = allTrace s i - ∑ d ∈ s.properDivisors, raw d i := by
  rw [← all_roots p,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    sum_biUnion (fun _ _ _ _ ne => IsPrimitiveRoot.disjoint ne),
    ← Nat.insert_self_properDivisors p.ne',sum_insert Nat.properDivisors.not_self_mem]
  unfold raw
  rw [add_sub_cancel_right]

end Compression

end
end LocalXII
