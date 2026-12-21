import Sw.Many

/-! Separating successive prime-power factors in the integral polynomial ring.
On a previous cycle, a new geometric sum acts by a positive scalar. -/
namespace Shortest
open Polynomial Finset Rays

noncomputable def layer (p m : ℕ) : ℤ[X] := ∑ i ∈ range p, X^(m*i)

variable {p m d k r n : ℕ} {F G : ℤ[X]}

theorem layer_identity (p m : ℕ) :
    (X^m-1)*layer p m = X^(p*m)-1 := by
  induction p with
  | zero => simp [layer]
  | succ p ih =>
    rw [layer,sum_range_succ,mul_add,← layer,ih,Nat.succ_mul,pow_add,Nat.mul_comm m p]
    ring

theorem layer_on_cycle (hd : d ∣ m) (i p : ℕ) (F : ℤ[X]) :
    slot d i (layer p m * F) = (p:ℤ)*slot d i F := by
  induction p with
  | zero => simp [layer]
  | succ p ih =>
    rw [layer,sum_range_succ,← layer,add_mul,map_add,ih,Nat.cast_succ,add_mul,one_mul]
    obtain ⟨v,hv⟩ := hd
    rw [mul_comm _ F,hv,mul_assoc d]
    congr 1
    generalize v*p = b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,pow_add,← mul_assoc,wrap,ih]

theorem layer_cancel (hp : 0 < p) (hd : 0 < d) (hm : d ∣ m)
    (h : X^d-1 ∣ layer p m * F) : X^d-1 ∣ F := by
  rw [cycle_iff hd] at h ⊢
  intro i hi
  have he := h i hi
  rw [layer_on_cycle hm] at he
  exact (mul_eq_zero.mp he).resolve_left (by omega)

theorem power_cancel {A L : ℤ[X]} (ha : A ≠ 0) (h : ∀ G, A ∣ L * G → A ∣ G)
    (hf : A^k ∣ L^r * F) : A^k ∣ F := by
  have once (v : ℕ) (P : ℤ[X]) (e : A ∣ L^v*P) : A ∣ P := by
    induction v with
    | zero => simpa using e
    | succ v ih =>
      rw [pow_succ',mul_assoc] at e
      exact ih (h _ e)
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have hd := (pow_dvd_pow A (show 1 ≤ k+1 by omega)).trans hf
    rw [pow_one] at hd
    obtain ⟨Q,hQ⟩ := once r _ hd
    rw [hQ,pow_succ',mul_left_comm,mul_dvd_mul_iff_left ha] at hf
    rw [hQ,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih hf)

theorem nonzero_cycle (hd : 0 < d) : (X^d-1 : ℤ[X]) ≠ 0 := by
  intro he
  have H := congrArg (Polynomial.eval (0:ℤ)) he
  simp [hd.ne'] at H

theorem peel {p m r : ℕ} (hp : 0 < p) (hf : (X^(p*m)-1)^r ∣ F) :
    ∃ G, F = (layer p m)^r * G ∧
      ∀ d k, 0 < d → d ∣ m → (X^d-1)^k ∣ F → (X^d-1)^k ∣ G := by
  rw [← layer_identity,mul_pow] at hf
  obtain ⟨G,hG⟩ := (dvd_mul_left _ _).trans hf
  refine ⟨G,hG,?_⟩
  intro d k hd hm hh
  rw [hG] at hh
  exact power_cancel (nonzero_cycle hd) (fun _ => layer_cancel hp hd hm) hh

noncomputable def tower (p : ℕ) (e : ℕ → ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | a+1 => layer p (p^a)^e (a+1) * tower p e a

theorem collect (hp : 0 < p) (e : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, (X^(p^i)-1)^e i ∣ F) :
    tower p e n * (X-1)^e 0 ∣ F := by
  induction n generalizing F with
  | zero => simpa [tower] using h 0 le_rfl
  | succ n ih =>
    have hx := h (n+1) le_rfl
    rw [pow_succ' p] at hx
    obtain ⟨G,hG,inheritP⟩ := peel hp hx
    have hh (i : ℕ) (hi : i ≤ n) : (X^(p^i)-1)^e i ∣ G :=
      inheritP _ _ (Nat.pow_pos hp) (pow_dvd_pow p hi) (h _ (by omega))
    rw [tower,mul_assoc,hG]
    exact mul_dvd_mul (dvd_refl _) (ih hh)

end Shortest
