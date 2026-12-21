import Sw.Segment

/-! Compact multiplicative certificates. An enclosure records a common
power of two and an exact residue for both applications. -/
namespace Shortest.Sieve

def modulus := 12118442562
structure Box where
  l : ℕ
  u : ℕ
  e : ℕ
  r : ℕ

def Covers (n : ℕ) (b : Box) : Prop :=
  b.l * 2^b.e ≤ n ∧ n ≤ b.u * 2^b.e ∧ n%modulus = b.r

def times (a b : Box) : Box := ⟨a.l*b.l, a.u*b.u, a.e+b.e, (a.r*b.r)%modulus⟩

theorem Covers.mul {m n : ℕ} {a b : Box} (h : Covers m a) (g : Covers n b) :
    Covers (m*n) (times a b) := by
  refine ⟨?_,?_,?_⟩
  · change a.l*b.l*2^(a.e+b.e) ≤ _
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul h.1 g.1
  · change _ ≤ a.u*b.u*2^(a.e+b.e)
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul h.2.1 g.2.1
  · exact (Nat.mul_mod m n _).trans (by rw [h.2.2,g.2.2]; rfl)

theorem Covers.exact (n : ℕ) : Covers n ⟨n,n,0,n%modulus⟩ := by
  simp [Covers]

def tested (x e l r : ℕ) : Bool := ((x >>> e) == l) && (x%modulus == r)

theorem confirm {s h w z e l r : ℕ} (hw : w ≤ 2^h) (hs : s=0 ∨ (2 < s ∧ z+1<s))
    (ht : s+w ≤ (z+2)^2) (test : tested (compute h s w z) e l r = true) :
    Covers (segment s w) ⟨l,l+1,e,r⟩ := by
  rw [tested,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,compute_spec hw hs ht,Nat.shiftRight_eq_div_pow] at test
  obtain ⟨eq,hm⟩ := test
  subst l
  refine ⟨Nat.div_mul_le_self _ _,?_,hm⟩
  change _ ≤ (segment s w / 2^e + 1) * 2^e
  rw [Nat.succ_mul]
  exact (Nat.lt_div_mul_add (Nat.two_pow_pos e)).le

theorem adj {s l k : ℕ} {a b : Box} (h : Covers (segment s l) a)
    (g : Covers (segment (s+l) k) b) : Covers (segment s (l+k)) (times a b) := by
  rw [segment_add]
  exact Covers.mul h g

theorem j_equal {h z x y : ℕ} (hw : y+1 ≤ 2^h) (ht : 0+(y+1) ≤ (z+2)^2)
    (htest : compute h 0 (y+1) z = x) : J y = x := by rw [J,← compute_spec hw (Or.inl rfl) ht,htest]

def wider (a b : Box) : Prop :=
  b.l * 2^b.e ≤ a.l * 2^a.e ∧ a.u * 2^a.e ≤ b.u * 2^b.e ∧ a.r = b.r
instance (a b : Box) : Decidable (wider a b) := by unfold wider; infer_instance

theorem Covers.reduce {x : ℕ} {a b : Box} (h : Covers x a) (e : wider a b) : Covers x b :=
  ⟨le_trans e.1 h.1, le_trans h.2.1 e.2.1, h.2.2.trans e.2.2⟩

end Shortest.Sieve
