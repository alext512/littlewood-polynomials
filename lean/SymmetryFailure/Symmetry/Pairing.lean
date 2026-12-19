import Symmetry.OddLift
import Symmetry.Mode
import Symmetry.Box

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The same bias is used for every frequency. A matched integer
polynomial computes its pairing up to the exact parity. -/

variable {n s k Z t L : ℕ} {u w : Seq ℝ} {g : Seq ℤ} {H : ℤ[X]}

structure Means (n s k Z : ℕ) (w : Seq ℝ) : Prop where
  bound : ∀ j, |w j| ≤ 3/4
  erase : ∀ a : Seq ℝ, act (delta Z ^ k) a = 0 → ∑ j ∈ range n, w j * a j = 0
  match29 : ∀ c : Seq ℝ, Repeats 29 c →
    ∑ j ∈ range n, w j * c j = (29:ℝ)^s * ∑ i ∈ range 29, (pattern i:ℝ)*c i

theorem Matched.on_cycle (h : Matched n s k Z H) {c : Seq ℝ} (p : Repeats 29 c) :
    act H c 0 = (29:ℝ)^s * ∑ i ∈ range 29, (pattern i:ℝ)*c i := by
  have t := act_kill h.cycle (repeats_iff.mp p)
  rw [act_sub,sub_eq_zero,act_mul] at t
  rw [t,act_C,profile_pairing]
  push_cast
  rfl

theorem Matched.pair (h : Matched n s k Z H) (hw : H.natDegree < n)
    (b : Means n s k Z w)
    (split : ∃ a c : Seq ℝ, (∀ i < n, u i = a i + c i) ∧
      act (delta Z ^ k) a = 0 ∧ Repeats 29 c) :
    ∑ i ∈ range n, w i * u i = act H u 0 := by
  obtain ⟨a,c,e,h0,p⟩ := split
  have ag : ∀ i < n, u i = (a+c) i := e
  rw [act_agree ag (by omega : 0+H.natDegree < n), act_plus,act_kill h.ideal h0,
    zero_add,h.on_cycle p,← b.match29 _ p]
  calc
    _ = ∑ i ∈ range n, (w i*a i + w i*c i) :=
      sum_congr rfl fun i hi => by rw [e i (mem_range.mp hi),mul_add]
    _ = _ := by rw [sum_add_distrib,b.erase a h0,zero_add]

theorem Matched.parity (h : Matched n s k Z H) (g : Seq ℤ) :
    ∃ z : ℤ, act H g 0 - (∑ i ∈ range n, g i) = 2*z := by
  have e : act (block 1 n) g 0 = ∑ i ∈ range n, g i := by simp [act_block]
  obtain ⟨T,eq⟩ := h.odd
  have t := congrArg (fun P => act P g 0) eq
  change act (block 1 n - H) g 0 = act (C 2 * T) g 0 at t
  rw [act_sub,Pi.sub_apply,e,act_mul,act_C,Int.cast_id] at t
  exact ⟨-act T g 0,by rw [mul_neg,← t,neg_sub]⟩

theorem even_phase (a : Setup t s k L Z n) (b : Means n s k Z w)
    (m : Matched n s k Z H) (hw : H.natDegree < n)
    (f : Plain k (u-liftZ g))
    (near : ∀ j < n, |u j| ≤ 1/2) (hs : (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t)) :
    (∀ i < n, |u i| ≤ tiny t) ∧
    ∃ z : ℤ, (∑ i ∈ range n, w i*u i) - ∑ i ∈ range n, (g i:ℝ) = 2 * z := by
  obtain ⟨small,split⟩ := mode a f near hs
  obtain ⟨z,e⟩ := m.parity g
  refine ⟨small,z,?_⟩
  rw [m.pair hw b split, f.integral ((pow_dvd_pow_of_dvd (delta_one Z) k).trans m.ideal)]
  unfold liftZ
  exact_mod_cast e

end

end Symmetry
