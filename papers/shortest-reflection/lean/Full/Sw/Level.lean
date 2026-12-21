import Sw.Tower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! A lower bound on weighted order over the integers. In each summand
one factor of p has the weight of φ powers of X-1. -/
namespace Shortest
open Polynomial Finset Rays

inductive Level (p φ n : ℕ) : ℤ[X] → Prop
  | term (a b : ℕ) (g : ℤ[X]) (h : n ≤ a*φ+b) :
      Level p φ n (C ((p:ℤ)^a) * ((X-1)^b * g))
  | add {f g} : Level p φ n f → Level p φ n g → Level p φ n (f+g)

variable {p φ m n k : ℕ} {F G : ℤ[X]}

theorem Level.mul (hf : Level p φ n F) (hg : Level p φ k G) :
    Level p φ (n+k) (F*G) := by
  induction hf with
  | add _ _ h1 h2 => rw [add_mul]; exact add h1 h2
  | term a b f h =>
    induction hg with
    | add _ _ h1 h2 => rw [mul_add]; exact add h1 h2
    | term c d g h' =>
      have he := Level.term (p:=p) (φ:=φ) (n:=n+k) (a+c) (b+d) (f*g)
        (by rw [Nat.add_mul]; omega)
      rw [pow_add,map_mul,pow_add] at he
      convert he using 1
      ring

theorem Level.constant (p φ : ℕ) (F : ℤ[X]) : Level p φ 0 F := by
  simpa using Level.term (p:=p) (φ:=φ) (n:=0) 0 0 F (by omega)

theorem Level.linear (p φ k : ℕ) : Level p φ k ((X-1)^k) := by
  simpa using Level.term (p:=p) (φ:=φ) (n:=k) 0 k 1 (by simp)

theorem Level.pow (h : Level p φ n F) (k : ℕ) : Level p φ (n*k) (F^k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact constant _ _ _
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul h

theorem Level.of_dvd (hh : Level p φ n F) (h : F ∣ G) : Level p φ n G := by
  obtain ⟨g,rfl⟩ := h
  exact hh.mul (constant _ _ _)

noncomputable def reduce (p : ℕ) : ℤ[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod p))

theorem red_zero (p : ℕ) (F : ℤ[X]) :
    reduce p F = 0 ↔ C (p:ℤ) ∣ F := by
  rw [C_dvd_iff_dvd_coeff]
  refine ⟨fun h i => ?_,fun h => ?_⟩
  · have hh := congrArg (fun P => Polynomial.coeff P i) h
    simpa [reduce,coeff_map,ZMod.intCast_zmod_eq_zero_iff_dvd] using hh
  · ext i
    simpa [reduce,coeff_map,ZMod.intCast_zmod_eq_zero_iff_dvd] using h i

theorem red_cycle (hp : Nat.Prime p) (e : ℕ) :
    reduce p ((X-1)^(p^e)) = X^(p^e)-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  simp [reduce, Polynomial.map_pow,sub_pow_char_pow]

theorem layer_mod (hp : Nat.Prime p) (e : ℕ) :
    C (p:ℤ) ∣ layer p (p^e) - (X-1)^((p-1)*p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← red_zero,map_sub,sub_eq_zero]
  have hn : (X^(p^e)-1 : (ZMod p)[X]) ≠ 0 := by
    intro he
    have H := congrArg (Polynomial.eval (0:ZMod p)) he
    rw [eval_sub,eval_pow,eval_X,eval_one,eval_zero,zero_pow (Nat.pow_pos hp.pos (n:=e)).ne'] at H
    exact zero_ne_one (sub_eq_zero.mp H)
  apply mul_left_cancel₀ hn
  have E := congrArg (reduce p) (layer_identity p (p^e))
  rw [map_mul] at E
  have L (d : ℕ) : reduce p (X^d-1) = X^d-1 := by simp [reduce]
  rw [L,L] at E
  rw [E, ← red_cycle hp, ← map_mul, ← pow_add, (jump_size hp).1,
    ← pow_succ' p,red_cycle hp]

theorem layer_level (hp : Nat.Prime p) {e : ℕ} (h : (p-1)*p^e ≤ φ) :
    Level p φ ((p-1)*p^e) (layer p (p^e)) := by
  obtain ⟨G,hG⟩ := layer_mod hp e
  rw [sub_eq_iff_eq_add.mp hG]
  refine .add ?_ (.linear _ _ _)
  simpa using Level.term (p:=p) (φ:=φ) (n:=(p-1)*p^e) 1 0 G (by simpa)

end Shortest
