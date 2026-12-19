import Nine.Caps

namespace Nine
open Finset

/-! The length determines the parity row after shifting its middle to zero. -/

def res (n : ℕ) : Fin 9 := ⟨n%9,by omega⟩
def center (d : Fin 9) := 5*(d-1)
def size (n : ℕ) (i : Fin 9) := ((range n).filter (fun j => j%9 = i.val)).card
def wanted (d i : Fin 9) : ℤ :=
  (d.val + (if (center d+i).val < d.val then 1 else 0) : ℤ) % 2
def Parities (d : Fin 9) (x : Vec) : Prop := ∀ i, x i%2 = wanted d i
def member (c : Column) (d : Fin 9) : Prop := d = res (2^c.val) ∨ d = -res (2^c.val)
def Mirror (r : Remainder) (x : Vec) : Prop := ∀ i, x (-i) = sgn r * x i

structure Profile (g : ℕ) (r : Remainder) (d : Fin 9) (x : Vec) : Prop where
  power : Cyclic (order g r) x
  parity : Parities d x

theorem size_formula (n : ℕ) (i : Fin 9) :
    size n i = n/9 + if i.val < n%9 then 1 else 0 := by
  let l := n/9 + if i.val < n%9 then 1 else 0
  change ((range n).filter (fun j => j%9 = i.val)).card = l
  rw [← card_range l]
  apply card_bij (fun j _ => j / 9)
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [mem_range]
    unfold l
    split <;> omega
  · intro j hj k hk e
    rw [mem_filter] at hj hk
    omega
  · intro j hj
    rw [mem_range] at hj
    unfold l at hj
    refine ⟨9*j+i.val,?_,by omega⟩
    rw [mem_filter, mem_range]
    split at hj <;> omega

theorem center_twice (d : Fin 9) : center d + center d = d - 1 := by
  fin_cases d <;> decide

theorem literal (n : ℕ) (hn : n%2 = 0) (i : Fin 9) :
    (size n (center (res n) + i) : ℤ) % 2 = wanted (res n) i := by
  rw [size_formula,wanted]
  have e : (res n).val = n%9 := rfl
  rw [e]
  split <;> omega

theorem three_odd (g : ℕ) : (3:ℤ)^g%2 = 1 := by
  induction g with
  | zero => rfl
  | succ g ih => rw [pow_succ,Int.mul_emod,ih]; decide

theorem odd_mul {a : ℤ} (e : a%2 = 1) (b : ℤ) : a*b%2 = b%2 := by
  rw [Int.mul_emod,e,one_mul,Int.emod_emod]

theorem scale_odd (g : ℕ) (r : Remainder) : (3 * scale g r) % 2 = 1 := by
  rw [scale_eq,three_odd]

theorem build_mod (g : ℕ) (r : Remainder) (v : Vec) (i : Fin 9) :
    build g r v i % 2 = (band r i + v i) % 2 := by
  simp only [build,Pi.smul_apply,Pi.add_apply,smul_eq_mul,unitCost,power]
  rw [odd_mul (three_odd _),Int.add_emod,odd_mul (three_odd _),← Int.add_emod]

variable {x : Vec} {g : ℕ} {r : Remainder} {c : Column} {d : Fin 9}

theorem Profile.neg (h : Profile g r d x) : Profile g r d (-x) := by
  refine ⟨h.power.neg,fun i => ?_⟩
  have e := h.parity i
  rw [Pi.neg_apply]
  omega

theorem unit_parity (h : member c d) :
    (wanted d 0 + wanted d 3 + wanted d 6)%2 = 0 ∧
    (wanted d 1 + wanted d 4 + wanted d 7)%2 = 1 ∧
    (wanted d 2 + wanted d 5 + wanted d 8)%2 = 1 := by
  rcases h with rfl | rfl <;> fin_cases c <;> decide

theorem Profile.project_odd (h : Profile g r d x) (m : member c d) {z : Triple}
    (e : proj x = (3*scale g r) • z) :
    z 0%2 = 0 ∧ z 1%2 = 1 ∧ z 2%2 = 1 := by
  have a (i : Fin 3) : proj x i % 2 = z i % 2 := by
    rw [e,Pi.smul_apply,smul_eq_mul,odd_mul (scale_odd g r)]
  rw [← a,← a,← a]
  have b := unit_parity m
  have t (i j k : Fin 9) :
      (x i + x j + x k)%2 = (wanted d i + wanted d j + wanted d k)%2 := by
    rw [← h.parity i,← h.parity j,← h.parity k]
    omega
  change (x 0 + x 3 + x 6)%2 = 0 ∧ (x 1 + x 4 + x 7)%2 = 1 ∧ (x 2 + x 5 + x 8)%2 = 1
  rwa [t,t,t]

end Nine
