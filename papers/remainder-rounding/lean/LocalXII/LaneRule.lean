import LocalXII.ParityGrid

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

def Lane (z : ℤ → ℤ) := ∃ d : ℤ, ∀ j k : ℤ, z (j+2*k) = z j + k*d

theorem jump_value (h : Lane z) (hp : 0 < p) (j : ℤ) :
    z (snap j p) - z (snap j (13*p)) = digit j p * (z (2*p) - z 0) := by
  obtain ⟨d,k⟩ := h
  have eq := (jump j hp).1
  have t := k (snap j (13*p)) (p*digit j p)
  rw [← mul_assoc,← eq,add_sub_cancel] at t
  rw [t,← zero_add (2*p),k]
  ring

theorem last_value (h : Lane z) (p j : ℤ) :
    z (snap j p) = z (j%2*p) + cell j p * (z (2*p) - z 0) := by
  obtain ⟨d,k⟩ := h
  have t := k (j%2*p) (p*cell j p)
  rw [← mul_assoc] at t
  rw [snap,t,← zero_add (2*p),k]
  ring

def stepAt (j : ℤ) (i : ℕ) := digit j (13^i)
def endAt (j : ℤ) (i : ℕ) := cell j (13^i)
def count (N : ℕ) (j : ℤ) (i : ℕ) : ℤ :=
  if i = N then endAt j i else stepAt j i
def entry (N : ℕ) (j : ℤ) (i a : ℕ) : ℤ :=
  (if i = N ∧ (a:ℤ) = j%2 then 1 else 0) +
  count N j i * ((if a = 2 then 1 else 0) - (if a = 0 then 1 else 0))

def place (i a : ℕ) : ℤ := a*13^i

theorem lane_total (h : Lane z) (j : ℤ) (N : ℕ) :
    (∑ i ∈ range N, stepAt j i * (z (2*13^i)-z 0)) = z j - z (snap j (13^N)) := by
  induction N with
  | zero => simp [snap_one]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,stepAt,← jump_value h (by positivity),pow_succ']
    ring

theorem lane_inner (h : Lane z) (j : ℤ) (N i : ℕ) :
    ∑ a ∈ range 3, entry N j i a * z (place i a) =
      if i = N then z (snap j (13^N)) else stepAt j i * (z (2*13^i)-z 0) := by
  rw [show (3:ℕ) = 2+1 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    sum_range_zero,zero_add]
  by_cases e : i = N
  · subst i
    rw [if_pos rfl,last_value h]
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with f|f <;>
      norm_num [entry,count,endAt,place,f] <;> ring
  · simp [entry,count,e,place]
    ring

theorem lane_out (h : Lane z) (j : ℤ) (N : ℕ) :
    (∑ i ∈ range (N+1), ∑ a ∈ range 3, entry N j i a * z (place i a)) = z j := by
  simp_rw [lane_inner h]
  rw [Finset.sum_range_succ,if_pos rfl]
  have low : (∑ i ∈ range N,
      if i = N then z (snap j (13^N)) else stepAt j i * (z (2*13^i)-z 0)) =
      z j - z (snap j (13^N)) := by
    apply Eq.trans _ (lane_total h j N)
    exact sum_congr rfl fun i hi => if_neg (mem_range.mp hi).ne
  rw [low,sub_add_cancel]

theorem entry_limit (hi : 0 ≤ j) (lo : j < 4*13^N) (i a : ℕ) :
    |entry N j i a| ≤ 6 := by
  rw [abs_le]
  have p : 0 < (13:ℤ)^i := by positivity
  by_cases eq : i = N
  · subst N
    have m := narrow p hi lo
    simp only [entry,count,if_true,endAt]
    split_ifs <;> norm_num <;> omega
  · have m := (jump j p).2
    rw [abs_le] at m
    simp only [entry,count,if_neg eq,stepAt]
    split_ifs <;> norm_num <;> omega

end Tracks

end Demo

end
end LocalXII
