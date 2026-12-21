import Sw.TuneReal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]}

variable {Z : ℤ[X]} {c t : ℤ}

open Symmetry

theorem main_div (s : Frame) (a : X^(s.P^s.m)-1 ∣ F)
    (b : phi s.Q ∣ F) : X^s.Q-1 ∣ F := by
  obtain ⟨H,eq⟩ := b
  rw [eq,Frame.Q,← phi_factor s.pr]
  rw [eq,Frame.Q,phi_layer s.pr] at a
  have l := layer_cancel s.pr.pos (pow_pos s.pr.pos _) (dvd_refl _) a
  exact (mul_comm _ _).dvd.trans (mul_dvd_mul_left _ l)

theorem Frame.complete_dvd (s : Frame) (h : 0 < r) :
    X^s.Q-1 ∣ s.complete r := by
  refine main_div s ((s.basic_dvd h).trans (s.begin_dvd _)) ?_
  rw [←s.full_id]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem factor s.end_free) _

theorem Matched.full (a : Matched s r n D R S)
    (h : Admitted s n r S) : X^s.Q-1 ∣ S-a.A :=
  main_div s (dvd_sub h.balance ((s.basic_dvd h.pos).trans a.initial)) a.prescribed

structure Ready (s : Frame) (r n : ℕ) (S A : ℤ[X]) (w : Seq ℝ) : Prop where
  odd : Parity n A
  len : A.natDegree < n
  zeros : (X-1)^r ∣ A
  sharp : ¬(X-1)^(r+1) ∣ A
  cycle : X^s.Q-1 ∣ S-A
  equal : Aligned s (r+1) n w A
  flat : ∀ i, |w i| ≤ 9995/10000

theorem tune_identity (e : Z - C c*A = s.complete r*T)
    (la : A.natDegree < n) (lz : Z.natDegree < n) (w : r*d+2*s.U^2 < n)
    (p : 0 < c) (q : 0 < d) (t : ℤ) :
    let b := adjust s r d Z T c t
    Aligned s (r+1) n (fun i => (b.coeff i:ℝ) / ↑(c*(d:ℤ)^r)) (vary s r A t) := by
  intro b U hu
  have l : r+2*s.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  have a := act_kill (adjust_cost d t e) hu
  rw [act_sub,sub_eq_zero,act_mul] at a
  have z := congrFun a 0
  rw [act_C,act_range _ _ _ (adjust_length lz w),act_range _ _ _ (vary_len la l t)] at z
  simp only [zero_add] at z
  have pos : (0:ℝ) < ↑(c*(d:ℤ)^r) := by positivity
  simp_rw [sub_mul,div_mul_eq_mul_div]
  unfold b
  rw [sum_sub_distrib,←sum_div,z,mul_div_cancel_left₀ _ pos.ne',sub_self]

theorem Matched.tune (a : Matched s r n D R S) (h : Admitted s n r S)
    (p : 0 < D) (q : 0 < d) (w : r*d+2*s.U^2 < n)
    (pay : D*8*(2^r*2^(2*s.U^2)) ≤ d^r*b)
    (fee : (↑(R+b:ℕ):ℝ)/D ≤ 9995/10000) :
    ∃ B w, Ready s r n S B w ∧ C (4:ℤ) ∣ B - a.A := by
  obtain ⟨T,e⟩ := a.agrees
  have g : (X-1)^r ∣ a.A := (dvd_mul_right _ _).trans a.initial
  obtain ⟨t,le,lo,hi⟩ := vary_exact g s T a.positive
  have l : r+2*s.U^2 < n := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ q) _) w
  refine ⟨_,_,⟨a.odd.vary s r t,vary_len a.lenA l _,lo,hi,?_,
    tune_identity e a.lenA a.lenZ w a.positive q t,?_⟩,vary_clear ..⟩
  · rw [vary,←sub_sub]
    exact dvd_sub (a.full h) (dvd_mul_of_dvd_left (s.complete_dvd h.pos) _)
  intro i
  have pc := a.positive
  have z : (0:ℝ) < ↑(a.cost*(d:ℤ)^r) := by positivity
  apply le_trans _ fee
  rw [abs_div,abs_of_pos z,div_le_div_iff₀ z (by positivity),mul_comm _ (D:ℝ),
    mul_comm (↑(R+b:ℕ):ℝ)]
  exact_mod_cast adjust_flat le a.flat pc pay i

end
end Shortest.Frequency
