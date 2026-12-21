import Sw.Encode

open Finset Block14
namespace Grid31

/-- Contributions of slots d to d+n-1. -/
def part (S a : Vec) (z : Word) (d n : ℕ) :=
  ∑ i ∈ range n, (nth a (d+i):ℤ) * z (nth S (d+i))

variable {S B : Vec} {d n : ℕ} {z : Word}

theorem indexed_eq (f : ℕ → ℕ) (r : ℕ) : indexed f r = f (r%31) := by
  change indexed f r = f (Nat.mod r 31)
  unfold indexed
  cases Nat.mod r 31 <;> rfl

theorem tag_mod {b t : ℕ} {x : ℤ} (hb : b ≤ 31)
    (e : x = 1-(b:ℤ)+2*t) : (tag b t:ℤ) ≡ x [ZMOD 31] := by
  change (((32-b+2*t : ℕ):ℤ)%31 = x%31)
  omega

theorem Proper.compute (a : Proper S B z d n) (coeffs : Vec) {x y : ℕ}
    (eq : x = code S B z d n + units B d n*y) :
    (top B coeffs d x n:ℤ) ≡ part S coeffs z d n [ZMOD 31] := by
  induction n generalizing y with
  | zero => simp [part,top]
  | succ n ih =>
    let b := nth B (d+n)
    let t := digit b (z (nth S (d+n)))
    obtain ⟨hb,ht,hz⟩ := a n (by omega)
    have lt := a.less.bound
    have e : x = code S B z d n + units B d n*(t+b*y) := by
      rw [eq,code,units_succ]
      dsimp only [t,b]
      ring
    have digit_eq : (x / units B d n) % b = t := by
      rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt lt,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    have prev := ih a.less e
    rw [part, sum_range_succ]
    change ((↑(top B coeffs d x n +
      tag b ((x / units B d n)%b) * nth coeffs (d+n)):ℤ)) ≡
      part S coeffs z d n + _ [ZMOD 31]
    rw [digit_eq,Nat.cast_add,Nat.cast_mul,mul_comm (tag b t:ℤ)]
    exact prev.add ((tag_mod hb hz).mul_left _)

theorem top_mod (a : Proper S B z d n) (coeffs : Vec) :
    (top B coeffs d (code S B z d n) n:ℤ) ≡ part S coeffs z d n [ZMOD 31] :=
  a.compute coeffs (y:=0) (by simp)

theorem part_cut (S a : Vec) (z : Word) (d n : ℕ) :
    part S a z 0 (d+n) = part S a z 0 d + part S a z d n := by
  simp only [part,sum_range_add,zero_add]

theorem fan_hit {b h v a t k : ℕ} {g : ℕ → ℕ} (ht : t < b)
    (sub : (g ((v+2*t*a)%31)).testBit k = true) :
    (fan h g v a b).testBit (k+t*h) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    change ((fan h g v a b) ||| (indexed g (v+2*b*a) <<< (b*h))).testBit _ = true
    rw [Nat.testBit_or,indexed_eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|e
    · rw [shifted sub,Bool.or_true]
    rw [ih e,Bool.true_or]

end Grid31
