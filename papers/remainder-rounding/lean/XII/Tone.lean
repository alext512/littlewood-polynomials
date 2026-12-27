import XII.Digit

/-! The integer reference word and the balanced odd-digit cycle. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Z p n k : ℕ}

def tone (p j : ℕ) : ℤ := if j = 0 then 0 else if j ≤ p/2 then 1 else -1

def maskSign (P i : ℕ) : ℤ :=
  if P.minFac = 2 then (if selected P i then 0 else 1)
  else tone P.minFac (digit P i)

def alternate (Z i : ℕ) : ℤ := (-1:ℤ)^(2*i/Z)

def pattern (P Z i : ℕ) := maskSign P i * alternate Z i

def pulse (P Z i : ℕ) : ℂ := pattern P Z i

theorem tone_zero (hp : Odd p) : ∑ j ∈ range p, tone p j = 0 := by
  obtain ⟨a,rfl⟩ := hp
  rw [two_mul,Finset.sum_range_succ',sum_range_add]
  have h1 (j : ℕ) (hj : j ∈ range a) : tone (a+a+1) (j+1) = 1 := by
    have := mem_range.mp hj
    rw [tone,if_neg (by omega),if_pos (by omega)]
  have h2 (j : ℕ) (hj : j ∈ range a) : tone (a+a+1) (a+j+1) = -1 := by
    rw [tone,if_neg (by omega),if_neg (by omega)]
  rw [sum_congr rfl h1,sum_congr rfl h2,tone,if_pos rfl]
  simp

theorem tone_cycle (hp : Odd p) (hz : p.Coprime Z) (i : ℕ) :
    ∑ j ∈ range p, tone p ((i+Z*j)%p) = 0 := by
  have ht := Nat.pos_of_ne_zero (show p ≠ 0 from fun e => by rw [e] at hp; simp at hp)
  let a := fun j => (i+Z*j)%p
  have h : Set.MapsTo a (range p) (range p) := fun j _ => mem_range.mpr (Nat.mod_lt _ ht)
  have he : Set.InjOn a (range p) := by
    intro x hx y hy hxy
    have hh : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime hz
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) (show i + Z*x ≡ i + Z*y [MOD p] from hxy))
    exact (Nat.mod_eq_of_lt (mem_range.mp hx)).symm.trans (Eq.trans hh
      (Nat.mod_eq_of_lt (mem_range.mp hy)))
  exact (sum_nbij (g:=tone p) a (fun j hj => h hj) he (surjOn_of_injOn_of_card_le a h he le_rfl)
    (fun _ _ => rfl)).trans (tone_zero hp)

theorem pattern_zero (hp : IsPrimePow P) {i : ℕ} (hi : selected P i) (Z : ℕ) :
    pattern P Z i = 0 := by
  simp only [pattern,maskSign,if_pos hi,tone,if_pos ((selected_iff hp i).mp hi),ite_self,
    zero_mul]

theorem pattern_sign (hp : IsPrimePow P) {i : ℕ} (hi : ¬selected P i) (Z : ℕ) :
    pattern P Z i = 1 ∨ pattern P Z i = -1 := by
  have hh : maskSign P i = 1 ∨ maskSign P i = -1 := by
    rw [maskSign,if_neg hi,tone,if_neg (mt (selected_iff hp i).mpr hi)]
    split_ifs <;> simp
  unfold pattern alternate
  rcases hh with h|h <;> rcases neg_one_pow_eq_or ℤ (2*i/Z) with e|e <;> simp [h,e]

theorem pulse_bound (hp : IsPrimePow P) (Z i : ℕ) : ‖pulse P Z i‖ ≤ 1 := by
  by_cases hi : selected P i
  · simp [pulse,pattern_zero hp hi]
  rcases pattern_sign hp hi Z with he|he <;> simp [pulse,he]

theorem digit_period (P : ℕ) : Function.Periodic (digit P) P := by
  intro i
  simp only [digit,← Nat.mod_mul_left_div_self,split_digit,Nat.add_mod_right]

theorem mask_period (P : ℕ) : Function.Periodic (maskSign P) P := by
  intro i
  unfold maskSign selected
  rw [Nat.add_mod_right,digit_period P i]

theorem Dyad.flip (h : Dyad Z) (i : ℕ) : alternate Z (i+Z/2) = -alternate Z i := by
  rw [alternate,alternate,mul_add,Nat.mul_div_cancel' h.even,Nat.add_div_right _ h.pp.pos,
    pow_succ,mul_neg_one]

theorem Dyad.period (h : Dyad Z) : Function.Periodic (alternate Z) Z := by
  intro i
  have he : i+Z = i+Z/2+Z/2 := by have := Nat.mul_div_cancel' h.even; omega
  rw [he,h.flip,h.flip,neg_neg]

end
end XII
