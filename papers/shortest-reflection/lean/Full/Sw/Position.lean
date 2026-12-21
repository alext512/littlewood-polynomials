import Sw.Rotation
import Sw.Three

namespace Shortest
open Reflection

def raw (R i : ℕ) : ℤ :=
  if R < 31 then (if i < R then 1 else 0)
  else if i < R-31 then 0 else 1

def address (j i : ℕ) := 29791*i+j

def piece (z : Word) (j : ℕ) (i : ℕ) := z (address j i)

variable {j i N R D C t s ρ : ℕ} {u z : Word}

theorem address_lt (hj : j < 29791) (hi : i < 31) : address j i < 923521 := by
  unfold address
  omega

theorem site_parity (hR : N%1847042 = 29791*R) (hj : j < 29791) (hi : i < 31) :
    (Rays.size N 923521 (address j i):ℤ)%2 = raw R i := by
  unfold Rays.size raw address
  split_ifs <;> omega

theorem site_cap (hN : N + 923521 ≤ 923521*((C+1)*D))
    (hj : j < 29791) (hi : i < 31) :
    Rays.size N 923521 (address j i) < (C+1)*D := by
  have he := (Rays.size_iff (n:=N) (show 0 < 923521 by decide)
    (address_lt hj hi)).mp rfl
  omega

theorem cap_normalized {x : ℤ} {b : ℕ} (h : Rays.Bounds b ((D:ℤ)*x))
    (hl : b < (C+1)*D) (hd : Odd D) :
    |x| ≤ (C:ℤ) ∧ x%2 = (b:ℤ)%2 := by
  have hd0 : (0:ℤ) < D := by exact_mod_cast hd.pos
  have he : |(D:ℤ)*x| ≤ (b:ℤ) := abs_le.mpr ⟨h.1,h.2.1⟩
  rw [abs_mul,abs_of_pos hd0] at he
  have hh : (b:ℤ) < (D:ℤ)*(C+1) := by rw [mul_comm]; exact_mod_cast hl
  have hx := lt_of_mul_lt_mul_left (he.trans_lt hh) hd0.le
  have he' : (D:ℤ)%2 = 1 := by exact_mod_cast (Nat.odd_iff.mp hd)
  have h2 := h.2.2
  rw [Int.mul_emod,he',one_mul,Int.emod_emod] at h2
  exact ⟨by omega,h2⟩

theorem piece_cap (H : Profile 31 29791 t s ρ (poly N u) z) (hu : Signs N u)
    (hD : D = 31^t) (hN : N+923521 ≤ 923521*((C+1)*D)) (hR : N%1847042 = 29791*R)
    (hj : j < 29791) (hi : i < 31) :
    |piece z j i| ≤ (C:ℤ) ∧ piece z j i%2 = raw R i := by
  have hc := row_capacity hu (by decide : 0 < 923521) (address_lt hj hi)
  have hz : row N u 0 923521 (address j i) = (D:ℤ)*piece z j i := by
    have hw : Shortest.weight u 0 = u := by funext l; simp [Shortest.weight]
    rw [← row_slot,hw,hD,Nat.cast_pow]
    exact H.read _
  rw [hz] at hc
  have ho : Odd D := by rw [hD]; exact (by decide : Odd (31:ℕ)).pow
  rw [← site_parity hR hj hi]
  exact cap_normalized hc (site_cap hN hj hi) ho

theorem piece_pass (H : Profile 31 29791 t s ρ (poly N u) z) (hs : 14 ≤ s)
    (hu : Signs N u) (hD : D = 31^t) (hN : N+923521 ≤ 923521*((C+1)*D))
    (hR : N%1847042 = 29791*R) (hj : j < 29791)
    {w v : ℕ} (hv : v ≤ 31)
    (shape : ∀ i < 31, raw R ((i+v)%31) = if i < w then 1 else 0) :
    Block14.Pass w C (rot v (piece z j)) := by
  have hl : Low (piece z j) := fun b hb => H.low j hj b (by omega)
  refine ⟨⟨?_,hl.rotate v hv⟩,?_⟩
  · intro i hi
    have he := piece_cap (i:=(i+v)%31) H hu hD hN hR hj (by omega)
    rw [shape i hi] at he
    exact he
  · rw [rot_sum]
    exact H.balance j hj

end Shortest
