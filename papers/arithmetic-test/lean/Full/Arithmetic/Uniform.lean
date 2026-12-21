import Arithmetic.Rigidity

/-! Theorem 1 of the integrated arithmetic paper. The unrestricted count
explicitly excludes both signs of reflection. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k : ℕ} {r : Bool} {v : ℕ → ℤ} {G P V : ℤ[X]} {a : ℝ} {f : Bits n}

def Reflection (n : ℕ) (σ : ℤ) (v : ℕ → ℤ) := ∀ j < n, v (n-1-j) = σ * v j

theorem exact_not_opposite (hn : 0 < n) (he : Obstruction.Exact n v k) :
    ¬Reflection n (-((-1:ℤ)^k)) v := by
  intro hr
  let Q := wordPoly ℤ n v
  have hd : Q.natDegree ≤ n-1 := word_degree _ _
  have hx : (X-1)^k ∣ Q := Symmetry.divisibility.mp he.1
  have hm : Mirror n (k+1) Q.coeff := by
    intro j hj
    rw [show Q = wordPoly ℤ n v from rfl,word_coeff _ (by omega),word_coeff _ hj,
      hr j hj,pow_succ,mul_neg_one]
  have ht := (turn_fixed_iff hn hd).mpr hm
  have hs : turn (k+1) (n-1) Q = -turn k (n-1) Q := by
    rw [turn,turn,pow_succ,mul_neg_one,_root_.map_neg,neg_mul]
  have ha := turn_extra hd hx (reverse_first k)
  rw [hs,neg_eq_iff_eq_neg] at ht
  rw [ht,show -Q-Q = -(2*Q) by ring] at ha
  have h1 : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  have ho : Obstruction.Order n v (k+1) :=
    Symmetry.divisibility.mpr (monic_dvd_twice (h1.pow _) (dvd_neg.mp ha))
  exact he.2 (ho k (Nat.lt_succ_self _))

theorem reflection_sign (hn : 0 < n) (he : Obstruction.Exact n v k)
    {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hr : Reflection n σ v) : σ = (-1:ℤ)^k := by
  by_contra h
  have heq : σ = -((-1:ℤ)^k) := by have := neg_one_pow_eq_or ℤ k; omega
  exact exact_not_opposite hn he (heq ▸ hr)

theorem Witness.no_reflection (hn : 0 < n) (h : Witness n k false P V G f)
    (σ : ℤ) (hs : σ = 1 ∨ σ = -1) : ¬Reflection n σ (signs f) := by
  intro hr
  rw [reflection_sign hn h.1 hs hr] at hr
  exact Bool.false_ne_true (h.2.1.mp hr)

theorem Witness.realizes (h : Witness n k r P V G f) :
    Realizes n P V G (fun j => (signs f j : ℝ)) := by
  have he : P*V ∣ wordPoly ℤ n (signs f) - P*G := h.2.2
  have ht := Polynomial.map_dvd toReal he
  rw [Polynomial.map_sub,word_map] at ht
  exact ht

def Realizations (m n k : ℕ) (r : Bool) (a : ℝ) (G : ℤ[X]) : Prop :=
  ∃ S : Finset (Bits n), Real.exp ((block m:ℝ)^eps m) ≤ (S.card:ℝ) ∧
    ∀ f ∈ S, Obstruction.Exact n (signs f) k ∧
      Realizes n (orderPoly m k) (listPoly (retained m k a)) G (fun j => (signs f j : ℝ)) ∧
      (r = true → Mirror n k (signs f)) ∧
      (r = false → ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ¬ Reflection n σ (signs f))

theorem Many.realizations (hn : 0 < n) (h : Many m n k r a G) :
    Realizations m n k r a G := by
  classical
  refine ⟨witnesses m n k r a G,h,?_⟩
  intro f hf
  have hw := (mem_filter.mp hf).2
  exact ⟨hw.1,hw.realizes,hw.2.1.mpr,by rintro rfl; exact Witness.no_reflection hn hw⟩

theorem theorem_one :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → ∀ a, Allowed m a →
      (AtLeast n k r → Box m n k r a 1) ∧
      (Box m n k r a (1-margin m a) → Exact n k r) ∧
      (∀ G, Success m n k r a (1-margin m a) G → Realizations m n k r a G) := by
  filter_upwards [necessity,counts_eventually] with m ho hi
  intro n k r hn hk a ha
  exact ⟨fun h => ho n k r hn hk h a,hi.sufficient hn ha,
    fun G h => (hi n k r hn hk a ha G h).realizations hn.pos⟩

theorem simultaneous_decisions :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, InBlock m n → n ∉ exceptions m → Decides m n :=
  decisions counts_eventually

end
end Arithmetic
