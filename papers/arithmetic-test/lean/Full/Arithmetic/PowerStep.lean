import Arithmetic.NormalizedMoment
import Arithmetic.Average

/-! Exact change in the power moment on addition of a scalar
multiple of (27). Signed averaging does not change that moment. -/
namespace Arithmetic.Legendre
open Polynomial Finset
noncomputable section

variable {m n k : ℕ} {a : ℝ} {D J P : ℤ[X]} {s : Finset ℕ}

theorem maps_low (hd : (X-1)^k ∣ P) : (X-1)^k ∣ P.map toReal := by
  simpa only [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] using
    Polynomial.map_dvd toReal hd

theorem maps_exact (he : ¬(X-1)^(k+1) ∣ P) : ¬(X-1)^(k+1) ∣ P.map toReal := by
  have hh : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  rw [← map_dvd_map toReal Int.cast_injective (hh.pow _),Polynomial.map_pow,
    Polynomial.map_sub,map_X,Polynomial.map_one] at he
  exact he

theorem same_power (hn : 0 < n) (hJ : J.natDegree ≤ n-1) (hd : (X-1)^k ∣ J)
    (he : 2*D = J + turn k (n-1) J) :
    powerMoment n k (D.map toReal) = powerMoment n k (J.map toReal) := by
  have ha : (X-1)^(k+1) ∣ D-J := by
    have hh : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
    apply monic_dvd_twice (hh.pow _)
    have hu : 2*(D-J) = turn k (n-1) J - J := by rw [mul_sub,he]; ring
    rw [hu]
    exact turn_extra hJ hd (reverse_first k)
  apply power_congr (natDegree_map_le.trans_lt ((average_le hJ he).trans_lt (by omega)))
    (natDegree_map_le.trans_lt (hJ.trans_lt (by omega)))
  rw [← Polynomial.map_sub]
  exact maps_low ha

def step (m k : ℕ) (s : Finset ℕ) : ℝ := (k.factorial:ℝ) * scalarProduct m k s

theorem step_pos (m k : ℕ) (s : Finset ℕ) : 0 < step m k s := by
  have := Nat.factorial_pos k
  have := scalarProduct_pos m k s
  unfold step
  positivity

theorem scalar_step (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (t : ℤ) :
    powerMoment n k ((pad m k s * C t).map toReal) = (t:ℝ) * step m k s := by
  have hp := pad_degree hm hk ht
  have := hm.2.2.trans hn.1
  have hh : (pad m k s * C t).natDegree < n :=
    natDegree_mul_le.trans_lt (by rw [natDegree_C]; omega)
  have he : (pad m k s * C t).map toReal =
      (X-1)^k * (productPoly m k s * C t).map toReal := by
    rw [pad_eq hm hk ha hs ht,mul_assoc,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_sub,map_X,Polynomial.map_one]
  rw [power_top (natDegree_map_le.trans_lt hh) he,eval_map]
  have hv := eval₂_at_apply (p := productPoly m k s * C t) toReal (1:ℤ)
  rw [map_one,eval_mul,eval_C,product_eval _ _ (fun _ he => powers_primePow (ht he))] at hv
  rw [hv,_root_.map_mul,map_natCast,step]
  change _ * (_ * (t:ℝ)) = _
  ring

theorem signed_step (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (t : ℤ) :
    let T := pad m k s * C (2*t)
    powerMoment n k (T.map toReal) = 2*(t:ℝ) * step m k s ∧
    powerMoment n k ((T + turn k (n-1) T).map toReal) = 4*(t:ℝ) * step m k s := by
  intro T
  have hp := pad_degree hm hk ht
  have := hm.2.2.trans hn.1
  have hn0 := hn.pos
  have hh : T.natDegree ≤ n-1 :=
    natDegree_mul_le.trans (by rw [natDegree_C]; omega)
  have he : (X-1)^k ∣ T := by
    rw [show T = pad m k s * C (2*t) from rfl,pad_eq hm hk ha hs ht,mul_assoc]
    exact dvd_mul_right _ _
  have hd := maps_low (turn_extra hh he (reverse_first k))
  rw [Polynomial.map_sub] at hd
  have hx := power_congr (natDegree_map_le.trans_lt ((turn_le k hh).trans_lt (by omega)))
    (natDegree_map_le.trans_lt (hh.trans_lt (by omega))) hd (n := n)
  have hv : powerMoment n k (T.map toReal) = 2 * (t:ℝ) * step m k s := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using scalar_step hm hn hk ha hs ht (2*t)
  refine ⟨hv,?_⟩
  rw [Polynomial.map_add,power_add,hx,hv]
  ring

end
end Arithmetic.Legendre
