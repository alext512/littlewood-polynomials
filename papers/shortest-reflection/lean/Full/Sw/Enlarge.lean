import Sw.Mixed
import Sw.Scale

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

def base (k q d : ℕ) := if d = 1 then k else if d ∣ q then 1 else 0
def lift (u : Seq ℝ) : Seq ℂ := fun i => u i

variable {k q L n i : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {A : ℤ[X]} {H : ℝ}

theorem lift_op (A : ℤ[X]) (u : Seq ℝ) : act A (lift u) = lift (act A u) := by
  funext j
  simp [act,lift,Polynomial.sum]

theorem base_high (k q : ℕ) {L : ℕ} (p : 0 < L) :
    delta 1 ^ k ∣ fieldP (orders L) (base k q) := by
  have hi : 1 ∈ orders L := orders_mem.mpr ⟨by decide,p⟩
  have h := dvd_prod_of_mem (fun e => phi e ^ base k q e) hi
  simpa only [delta,pow_one,base,if_true,phi,cyclotomic_one] using h

theorem base_cycle (k0 : 0 < k) (p : 0 < q) (w : q ≤ L) :
    delta q ∣ fieldP (orders L) (base k q) := by
  rw [delta,← prod_cyclotomic_eq_X_pow_sub_one p]
  have sub : q.divisors ⊆ orders L := fun i hi => orders_mem.mpr
    ⟨Nat.pos_of_mem_divisors hi,(Nat.le_of_dvd p (Nat.mem_divisors.mp hi).1).trans w⟩
  have g : fieldP q.divisors (base k q) ∣ fieldP (orders L) (base k q) := by
    unfold fieldP
    apply prod_dvd_prod_of_subset
    exact sub
  refine dvd_trans ?_ g
  unfold fieldP
  apply prod_dvd_prod_of_dvd
  intro i hi
  have e : 1 ≤ base k q i := by
    unfold base
    split
    · exact k0
    · rw [if_pos (Nat.mem_divisors.mp hi).1]
  exact dvd_pow_self _ (by omega)

theorem base_low (pl : 0 < L) (kl : k ≤ L) (q : ℕ) :
    ∀ i ∈ orders L, base k q i ≤ L := by
  intro i _
  unfold base
  split_ifs <;> omega

theorem integral_base (k0 : 0 < k) (pq : 0 < q) (w : q ≤ L)
    (p : Repeats q c) (f : Plain k (u - liftZ g - c)) :
    Integral (act (fieldP (orders L) (base k q)) (lift u)) := by
  rw [lift_op,mixed_zero f p (base_high k q (pq.trans_le w)) (base_cycle k0 pq w)]
  intro j
  exact ⟨_,Complex.ofReal_intCast _⟩

theorem make_full (s : Cut k q L A) (k0 : 0 < k) (pq : 0 < q) (w : q ≤ L) (kl : k ≤ L)
    (p : Repeats q c) (f : Plain k (u - liftZ g - c)) (small : ∀ i < n, |u i| ≤ H)
    (pc : 0 ≤ H) (slack : L*H < 1) (wide : L*(L+1)+L ≤ n) :
    ∃ (U : Seq ℝ) (G : Seq ℤ) (μ : ℕ → ℕ),
      (∀ i < n, U i = u i) ∧ (∀ i < n, G i = g i) ∧ Plain k (U - liftZ G - c) ∧
      Tight (orders L) L (lift U) (base k q) μ ∧ Bound n (lift U) H ∧
      Integral (act (fieldP (orders L) (base k q)) (lift U)) := by
  obtain ⟨U,G,e,t,m,dil⟩ := mixed_tests s p f small pc slack wide
  have step (b) (l : 0 < b) (hi : b ≤ L+1) : act (A.comp (X^b)) (lift U) = 0 := by
    rw [lift_op,dil b l hi]
    funext j; simp [lift]
  obtain ⟨μ,hμ⟩ := tight s.width.le s.unit step (base_low (pq.trans_le w) kl q)
  refine ⟨U,G,μ,e,t,m,hμ,?_,integral_base k0 pq w p m⟩
  intro j hj
  simpa [lift,e j hj] using small j hj

end
end Shortest.Frequency
