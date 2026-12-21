import Sw.Bits

namespace Shortest.Sieve
variable {s i j d k l z : ℕ}

theorem shift_mod (hd : 0 < d) :
    (d-s%d)%d ≤ i ∧ d ∣ i - (d-s%d)%d ↔ d ∣ s+i := by
  have he : d ∣ s+(d-s%d)%d := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod,← Nat.mod_add_mod,
      Nat.add_sub_of_le (Nat.mod_lt s hd).le,Nat.mod_self]
  have hr := Nat.mod_lt (d-s%d) hd
  constructor
  · rintro ⟨le,h⟩
    have := Nat.dvd_add he h
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at this
  intro h
  have hi : (d-s%d)%d ≤ i := by
    by_contra hn
    have hdv := Nat.dvd_sub he h
    rw [Nat.add_sub_add_left] at hdv
    have := Nat.le_of_dvd (by omega) hdv
    omega
  exact ⟨hi,by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h he⟩

theorem test_mask (hd : 2 ≤ d) (hi : i < l) (hs : s=0 ∨ d < s) :
    (mask s l d).testBit i = true ↔ d < s+i ∧ d ∣ s+i := by
  rw [mask,striding (by omega) hi]
  split
  next h =>
    subst s
    rw [zero_add]
    constructor
    · rintro ⟨he,h⟩
      exact ⟨by omega,by simpa only [Nat.sub_add_cancel he] using (Nat.dvd_add h (Nat.dvd_add (dvd_refl d) (dvd_refl d)))⟩
    rintro ⟨he,h⟩
    have : d ∣ i-d := Nat.dvd_sub h (dvd_refl d)
    have := Nat.le_of_dvd (by omega : 0 < i-d) this
    exact ⟨by omega,Nat.dvd_sub h (Nat.dvd_add (dvd_refl d) (dvd_refl d))⟩
  next h =>
    rw [shift_mod (by omega),and_iff_right (by omega : d < s+i)]

def blocked (s l z : ℕ) :=
  Nat.rec (motive:= fun _ => ℕ) (if s=0 then 7 else 0)
    (fun i r => r ||| mask s l (i+2)) z

theorem test_blocked (hi : i < l) (hs : s=0 ∨ (2 < s ∧ z+1<s)) :
    (blocked s l z).testBit i = true ↔
      s+i ≤ 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ z+1 ∧ d < s+i ∧ d ∣ s+i := by
  induction z with
  | zero =>
    rw [show blocked s l 0 = (if s=0 then 7 else 0) by rfl]
    have hn : ¬∃ d, 2 ≤ d ∧ d ≤ 0+1 ∧ d < s+i ∧ d ∣ s+i := by omega
    rw [or_iff_left hn]
    split
    next h =>
      rw [show (7:ℕ)=ones 3 by decide,test_ones,decide_eq_true_iff]
      omega
    next h => simp [show ¬s+i ≤ 2 by omega]
  | succ z ih =>
    rw [show blocked s l (z+1) = blocked s l z ||| mask s l (z+2) by rfl,
      Nat.testBit_or,Bool.or_eq_true,ih (by omega),test_mask (by omega) hi (by omega)]
    constructor
    · rintro ((h|⟨d,a,b,c,e⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨d,a,by omega,c,e⟩
      · exact Or.inr ⟨z+2,by omega,by omega,h⟩
    rintro (h|⟨d,a,b,c,e⟩)
    · exact Or.inl (Or.inl h)
    by_cases h : d = z+2
    · exact Or.inr (h ▸ And.intro c e)
    exact Or.inl (Or.inr ⟨d,a,by omega,c,e⟩)

theorem test_prime (hi : i < l) (hs : s=0 ∨ (2 < s ∧ z+1<s))
    (ht : s+l ≤ (z+2)^2) :
    (blocked s l z).testBit i = false ↔ 2 < s+i ∧ Nat.Prime (s+i) := by
  rw [← Bool.not_eq_true,test_blocked hi hs]
  constructor
  · intro hn
    have hh : 2 < s+i := by omega
    refine ⟨hh,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩
    intro m hm he hd
    have sq := Nat.le_sqrt.mp he
    have hb : m < z+2 := by
      by_contra h
      have := Nat.mul_self_le_mul_self (show z+2 ≤ m by omega)
      rw [pow_two] at ht
      omega
    have hm' : m < s+i := by
      have := Nat.mul_le_mul_right m hm
      omega
    exact hn (Or.inr ⟨m,hm,by omega,hm',hd⟩)
  rintro ⟨h,hp⟩ (le|⟨d,a,_,c,e⟩)
  · omega
  exact (Nat.prime_def_lt'.mp hp).2 d a c e

end Shortest.Sieve
