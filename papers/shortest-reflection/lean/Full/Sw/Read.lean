import Sw.Lucas

namespace Shortest
open Polynomial Finset Rays

variable {p m q b : ℕ} {G : ℤ[X]}

theorem folded_zero (hp : Nat.Prime p) (hq : ∃ t, q = p^t) (hb : b ≤ q)
    (hg : (X-1)^b ∣ reduce p G) (t : ℕ) (ht : t < b) :
    ∑ i ∈ range q, (slot q i G : ZMod p) * (i.choose t:ZMod p) = 0 := by
  let R : ℤ[X] := ∑ i ∈ range q, C (slot q i G) * X^i
  have hq0 : 0 < q := by
    obtain ⟨e,rfl⟩ := hq
    exact Nat.pow_pos hp.pos
  have hr : X^q-1 ∣ G - R := cycle_remainder hq0 _
  have hid : (X-1)^q = reduce p (X^q-1) := by
    obtain ⟨e,rfl⟩ := hq
    rw [show reduce p (X^(p^e)-1) = X^(p^e)-1 by simp [reduce], ← red_cycle hp]
    simp [reduce]
  have hz : (X-1)^b ∣ reduce p R := by
    have d := map_dvd (reduce p) hr
    rw [← hid,map_sub] at d
    have dd := dvd_sub hg ((pow_dvd_pow _ hb).trans d)
    rwa [sub_sub_cancel] at dd
  let T := compRingHom (X+1 : (ZMod p)[X])
  have eX : T X = X+1 := by simp [T]
  have eC (a : ℤ) : T (reduce p (C a)) = C (a:ZMod p) := by simp [T,reduce]
  have eR : T (reduce p X) = X+1 := by simp [T,reduce]
  have hh := map_dvd T hz
  rw [map_pow,map_sub,eX,map_one,add_sub_cancel_right] at hh
  have c := X_pow_dvd_iff.mp hh t ht
  simp only [R,map_sum,map_mul,map_pow,eR,eC,finset_sum_coeff,coeff_C_mul,
    coeff_X_add_one_pow] at c
  exact c

theorem rectangles {R : Type} [AddCommMonoid R] (p m : ℕ) (u : ℕ → R) :
    ∑ j ∈ range (p*m), u j = ∑ a ∈ range m, ∑ i ∈ range p, u (m*i+a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ _ p,sum_add_distrib,Nat.mul_comm p m]

def digit (p m : ℕ) (z : ℕ → ℤ) (j t : ℕ) : ℤ :=
  ∑ i ∈ range p, (i.choose t:ℤ)*z (m*i+j)

theorem read_digits (hp : Nat.Prime p) (hm : ∃ e, m = p^e)
    (hb : b ≤ p*m) (hg : (X-1)^b ∣ reduce p G) (a t : ℕ)
    (ha : a < m) (ht : m*t+a < b) :
    ∑ j ∈ range m, (digit p m (fun u => slot (p*m) u G) j t:ZMod p) * (j.choose a:ZMod p) = 0 := by
  have hq : ∃ e, p*m = p^e := by
    obtain ⟨e,rfl⟩ := hm
    exact ⟨e+1,(pow_succ' _ _).symm⟩
  have he := folded_zero hp hq hb hg _ ht
  rw [rectangles p m] at he
  refine Eq.trans (sum_congr rfl fun j hj => ?_) he
  rw [digit,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,Int.cast_natCast,lucas hp hm (mem_range.mp hj) ha]
  ring

theorem inject_triangular {R : Type} [CommRing R] (v : ℕ → R)
    (hz : ∀ a < m, ∑ j ∈ range m, v j * (j.choose a:R) = 0) :
    ∀ a < m, v a = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv := hz m (by omega)
    rw [sum_range_succ, Nat.choose_self,Nat.cast_one,mul_one,
      sum_eq_zero (fun j hj => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj),
        Nat.cast_zero,mul_zero]),zero_add] at hv
    have h' (a : ℕ) (ha : a < m) : ∑ j ∈ range m, v j * (j.choose a:R) = 0 := by
      simpa only [sum_range_succ,hv,zero_mul,add_zero] using hz a (by omega)
    intro a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt|rfl
    · exact ih h' _ hlt
    · exact hv

end Shortest
