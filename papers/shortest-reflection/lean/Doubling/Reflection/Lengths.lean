import Reflection.Double

namespace Reflection

/-- Order and symmetry always use the requested r. -/
def Possible (r : ℕ) (exactly reflected : Bool) (n : ℕ) :=
  0 < n ∧ ∃ f, Signs n f ∧ Vanishes n r f ∧ (exactly = true → moment n f r ≠ 0) ∧
    (reflected = true → Prescribed n r f)

def Least (P : ℕ → Prop) (n : ℕ) := P n ∧ ∀ x, P x → n ≤ x

def Requested (r : ℕ) (reflected : Bool) (N : ℕ) :=
  Least (Possible r false reflected) N ∧ Least (Possible r true reflected) N

def Four (N r : ℕ) :=
  Requested r false N ∧ Requested r true (if r % 2 = 1 then N else 2*N)

/-- At the requested order, the supplied exact witness has negative
symmetry if the request is odd. There is no symmetry premise for even r. -/
def Supplied (N r : ℕ) :=
  ∃ f, Signs N f ∧ Exact N r f ∧ (Odd r → Signed N (-1) f)

/-- Compulsory length from §6, used only below 2N. -/
def Compulsory (N lo : ℕ) :=
  ∀ n, 0 < n → n < 2*N → ∀ f, Signs n f → Vanishes n lo f → N ∣ n

variable {N n r lo : ℕ} {a b : Bool}

theorem Possible.weaken (h : Possible r a b n) : Possible r false b n := by
  obtain ⟨len, f, s, ord, _, sig⟩ := h
  exact ⟨len,f,s,ord,by simp,sig⟩

theorem Possible.double (h : Possible r a b n) : Possible r a true (2*n) := by
  obtain ⟨len, f, s, ord, top, _⟩ := h
  obtain ⟨ss,rr,oo,tt⟩ := doubling s ord
  exact ⟨by omega,_,ss,oo,(fun e => by rw [tt]; exact mul_ne_zero (by decide) (top e)),
    fun _ => rr⟩

theorem least_pair (hit : Possible r true b N) (lower : ∀ n, Possible r false b n → N ≤ n) :
    Requested r b N :=
  ⟨⟨hit.weaken,lower⟩,⟨hit,fun n h => lower n h.weaken⟩⟩

theorem Supplied.free (h : Supplied N r) (len : 0 < N) : Possible r true false N := by
  obtain ⟨f,s,o,_⟩ := h
  exact ⟨len,f,s,o.1,fun _ => o.2,by simp⟩

theorem Supplied.odd (h : Supplied N r) (len : 0 < N) (hr : Odd r) :
    Possible r true true N := by
  obtain ⟨f,s,o,t⟩ := h
  exact ⟨len,f,s,o.1,fun _ => o.2,fun _ => (prescribed_odd hr).mpr (t hr)⟩

theorem Compulsory.short (h : Compulsory N lo) (lr : lo ≤ r) (up : n < 2*N)
    (p : Possible r a b n) : n = N := by
  obtain ⟨len,f,s,o,_⟩ := p
  obtain ⟨x,eq⟩ := h n len up f s (o.lower lr)
  rcases Nat.lt_trichotomy x 1 with small|one|big
  · rw [show x=0 by omega, mul_zero] at eq
    omega
  · rwa [one, mul_one] at eq
  · have := Nat.mul_le_mul_right N (show 2 ≤ x by omega)
    rw [Nat.mul_comm x N, ← eq] at this
    omega

theorem Compulsory.lower (h : Compulsory N lo) (lr : lo ≤ r)
    (p : Possible r a b n) : N ≤ n := by
  rcases lt_or_ge n (2*N) with up|up
  · exact (h.short lr up p).ge
  · omega

end Reflection
