import SignReserve.Scale
import SignReserve.Grid

namespace SignReserve
open Finset
noncomputable section

def start (r q n u j : ℕ) := min (j / q^u) (n / q^u - r)

def lower (d r q n u j : ℕ) :=
  min (min (start r q n u j) (start r q n (u+1) j * q)) (n / q^u - width d q n)

def path (r q n j u : ℕ) := block r q u (start r q n u j)

variable {d r q n u j : ℕ}

theorem Scale.inside (s : Scale d r q n) (hu : u ≤ depth d q n) :
    start r q n u j + r ≤ n / q^u := by
  have a := s.room hu
  have b := s.wide
  unfold start
  omega

theorem Scale.initial (s : Scale d r q n) (hj : j < n) :
    ∃ i : Fin r, path r q n j 0 i = j := by
  have hr := s.dim
  let a := start r q n 0 j
  have hs : a = min j (n-r) := by simp [a,start]
  refine ⟨⟨j-a,by omega⟩,?_⟩
  change (a+(j-a))*q^0 = j
  rw [pow_zero,mul_one]
  omega

theorem path_start (i : Fin r) : path r q n 0 0 i = i.val := by
  simp [path,block,grid,start]

theorem Scale.in_range (s : Scale d r q n) (hu : u < depth d q n)
    (j : ℕ) {i : ℕ} (hi : i < width d q n) :
    grid q u (lower d r q n u j) i < n := by
  have a := s.room hu.le
  have b : lower d r q n u j + i < n / q^u := by unfold lower; omega
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b (pow_pos s.prime.pos _))
    (Nat.div_mul_le_self _ _)

theorem Scale.top_in (s : Scale d r q n) {i : ℕ} (hi : i < width d q n) :
    grid q (depth d q n) 0 i < n := by
  rw [grid,zero_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi (pow_pos s.prime.pos _))
    (Nat.div_mul_le_self _ _)

/-- Both successive r-blocks are inside this one fine window. -/
theorem Scale.transfer (s : Scale d r q n) (hu : u < depth d q n) (hj : j < n) :
    let a := lower d r q n u j
    let x := start r q n u j
    let y := start r q n (u+1) j
    a ≤ x ∧ x+r ≤ a+width d q n ∧ a ≤ y*q ∧ (y+r)*q ≤ a+width d q n := by
  let f := j/q^u
  let x := start r q n u j
  let y := start r q n (u+1) j
  have b : j / q^(u+1) = f/q := by rw [pow_succ,← Nat.div_div_eq_div_mul]
  have x0 : x ≤ f ∧ f ≤ x+r := by
    have : j/q^u ≤ n/q^u := Nat.div_le_div_right hj.le
    unfold x start f
    omega
  have y0 : y ≤ f/q ∧ f/q ≤ y+r := by
    have : j/q^(u+1) ≤ n/q^(u+1) := Nat.div_le_div_right hj.le
    unfold y start
    rw [b] at this ⊢
    omega
  have yf := (Nat.mul_le_mul_right q y0.1).trans (Nat.div_mul_le_self _ _)
  have fy := (Nat.div_lt_iff_lt_mul s.prime.pos).mp
    (show f/q < y+r+1 by omega)
  have xx : x+r ≤ n/q^u := s.inside hu.le
  have yy : (y+r)*q ≤ n/q^u := by
    rw [← Nat.le_div_iff_mul_le s.prime.pos,Nat.div_div_eq_div_mul,←pow_succ]
    exact s.inside hu
  have a := s.room hu.le
  have w := s.wide
  have w1 : x+r ≤ y*q+width d q n := by
    rw [add_assoc y,add_mul] at fy
    omega
  have w2 : (y+r)*q ≤ x+width d q n := by
    rw [add_mul]
    rw [add_mul,one_mul] at w
    omega
  change let a := min (min x (y*q)) (n/q^u-width d q n)
         a ≤ x ∧ x+r ≤ a+width d q n ∧ a ≤ y*q ∧ (y+r)*q ≤ a+width d q n
  have : r ≤ width d q n := by omega
  have qr : r*q ≤ width d q n := by rw [add_mul,one_mul] at w; omega
  rw [add_mul] at yy w2
  dsimp only
  rw [add_mul y]
  omega

end
end SignReserve
