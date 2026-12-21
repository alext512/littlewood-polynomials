import Sw.Enlarge
import Sw.Exceptions
import Sw.Log

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L n G : ℕ} {a : Seq ℂ}
  {bad : Finset ℕ} {μ : ℕ → ℕ} {B : ℝ}

structure Restriction (L k q n G : ℕ) (μ : ℕ → ℕ) : Prop where
  lower : ∀ i ∈ orders L, base k q i ≤ μ i
  upper : ∀ i ∈ orders L, μ i ≤ L
  pay : ∀ d ∈ orders L, base k q d < μ d →
    let b := μ d - 1
    (G:ℝ) + b*(lg n - lg (6*max 1 b*d)) - lg d ≤
      ∑ e ∈ (orders L).erase d, lg (price d e (μ e))

theorem restrict (h : Tight (orders L) L a (base k q) μ)
    (wide : 12*L^4 ≤ n) (b : Bound n a ((2^G)⁻¹))
    (ic : Integral (act (fieldP (orders L) (base k q)) a)) :
    Restriction L k q n G μ := by
  refine ⟨h.1.lower,h.1.upper,?_⟩
  intro d hd he
  have po := (orders_mem.mp hd).1
  have pL := po.trans_le (orders_mem.mp hd).2
  have pn : 0 < n := lt_of_lt_of_le (by positivity) wide
  have price_pos : ∀ i ∈ (orders L).erase d, 0 < price d i (μ i) :=
    fun i hi => (choice po (orders_mem.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1 _).2
  obtain ⟨t,_,e,m⟩ := begin_test h hd he ic (by positivity) b wide
  rw [← lg_prod price_pos]
  exact measure po pn (prod_pos price_pos) e m

/-- A close character on a finite sample. No global polynomial recurrence,
frequency list or upper bound on the unobserved values is assumed. -/
theorem characterize (s : Cut k q L A) (pk : 0 < k) (pq : 0 < q)
    (w : q ≤ L) (kl : k ≤ L) (wide : 12*L^4 ≤ n) (p : Repeats q c)
    (f : Plain k (u - liftZ g - c)) (near : ∀ i < n, |u i| ≤ 1/2)
    (sub : bad ⊆ range n) (low : 32*L^3*bad.card ≤ n)
    (allowed : surplus n u bad ≤ B)
    (slack : 32*(L:ℝ)^3*B ≤ n*((2^G)⁻¹)^2)
    (tiny : (L:ℝ)*(2^G)⁻¹ < 1) :
    ∃ (U : Seq ℝ) (μ : ℕ → ℕ), (∀ i < n, U i = u i) ∧
      (∀ i < n, |U i| ≤ (2^G:ℝ)⁻¹) ∧ Restriction L k q n G μ ∧
      act (fieldP (orders L) μ) U = 0 := by
  have pl := pq.trans_le w
  have x : L ≤ L^4 := Nat.le_self_pow (by decide) _
  have y : L^2 ≤ L^4 := Nat.pow_le_pow_right pl (by decide)
  have fit : L*(L+1)+L ≤ n := by rw [Nat.mul_add,mul_one,← pow_two]; omega
  have eq := off_small s p f near (by omega) sub low allowed (by positivity) slack
  obtain ⟨U,_,m,e,_,_,t,r,ic⟩ := make_full s pk pq w kl p f eq (by positivity) tiny fit
  refine ⟨U,m,e,fun i hi => by rw [e i hi]; exact eq i hi,restrict t wide r ic,?_⟩
  have z := t.1.kills
  rw [lift_op] at z
  funext j
  simpa [lift] using congrFun z j

end
end Shortest.Frequency
