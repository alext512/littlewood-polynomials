import Block14.Rule

namespace Block14

def sieve (w C d : ℕ) : List Rule → ℕ
  | [] => 2^(C^d) - 1
  | r::rs => rowMask w C d r &&& sieve w C d rs

variable {w C d : ℕ} {σ : ℤ} {rs : List Rule} {z : Word}

theorem survives (f : Frame w C d) (m : Modular w C z) (s : Aligned w σ z)
    (v : rs.all (valid w d σ) = true) :
    (sieve w C d rs).testBit (code C z d) = true := by
  induction rs with
  | nil =>
    have lt := code_lt (starts_of_modular m f.length rfl f.cap f.width)
    rw [sieve,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at v
    rw [sieve,Nat.testBit_and,hit f m s v.1,ih v.2]
    rfl

theorem excluded (f : Frame w C d) (m : Modular w C z) (s : Aligned w σ z)
    (v : rs.all (valid w d σ) = true) (h : sieve w C d rs = 0) : False := by
  have t := survives f m s v
  rw [h,Nat.zero_testBit] at t
  contradiction

end Block14
