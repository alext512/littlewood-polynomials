import Sw.Minimal

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d n b L : ℕ} {a : Seq ℂ} {m μ : ℕ → ℕ} {H : ℝ}

theorem radius_bound (hd : d ∈ orders L) (bound : ∀ i ∈ orders L, μ i ≤ L) :
    radius d ((orders L).erase d) μ ≤ 3*L^4 := by
  have ⟨p,h⟩ := orders_mem.mp hd
  have ph : L ≤ L^4 := Nat.le_self_pow (by decide) _
  have sub := erase_subset d (orders L)
  have gs : (∑ e ∈ (orders L).erase d, μ e*(d*e)) ≤ L^4 := by
    calc
      _ ≤ ∑ _ ∈ (orders L).erase d, L*(L*L) := by
        apply sum_le_sum
        intro e he
        exact Nat.mul_le_mul (bound e (sub he))
          (Nat.mul_le_mul h (orders_mem.mp (sub he)).2)
      _ ≤ L^4 := by
        rw [sum_const,smul_eq_mul,← show L*(L*(L*L))=L^4 by ring]
        exact Nat.mul_le_mul_right _ (le_trans (card_le_card sub) (orders_card L).le)
  unfold radius
  omega

theorem stride (hd : d ∈ orders L) (hm : ∀ i ∈ orders L, μ i ≤ L)
    (wide : 12*L^4 ≤ n) (hb : b ≤ L) :
    ∃ h : ℕ, 0 < h ∧ n ≤ 3*max 1 b*d*h ∧
      radius d ((orders L).erase d) μ + b*(h*d) ≤ n := by
  have ⟨p,h⟩ := orders_mem.mp hd
  have pL := p.trans_le h
  let w := max 1 b*d
  have pw : 0 < w := by unfold w; positivity
  have ew : w ≤ L^4 :=
    le_trans (Nat.mul_le_mul (max_le pL hb) h)
      (by rw [← pow_two]; exact Nat.pow_le_pow_right pL (by decide))
  let t := n/(2*w)
  have u : 2*w*t ≤ n := Nat.mul_div_le n _
  have l : n < (t+1)*(2*w) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*w)).mp (Nat.lt_succ_self _)
  have v : 2 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < 2*w)).mpr (by omega)
  have e : b*(t*d) ≤ w*t := by
    rw [Nat.mul_comm t d,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..))
  have g := radius_bound hd hm
  refine ⟨t,by omega,?_,?_⟩
  · rw [Nat.mul_assoc 3]
    change n ≤ 3*w*t
    nlinarith
  · rw [Nat.mul_assoc] at u
    omega

theorem begin_test (h : Tight (orders L) L a m μ)
    (hd : d ∈ orders L) (ne : m d < μ d)
    (ic : Integral (act (fieldP (orders L) m) a))
    (pos : 0 ≤ H) (bound : Bound n a H) (wide : 12*L^4 ≤ n) :
    let b := μ d - 1
    ∃ t : ℕ, 0 < t ∧ n ≤ 3*max 1 b*d*t ∧
      (t:ℝ)^b ≤ d*((cost d ((orders L).erase d) μ:ℝ)*(2^b*H)) := by
  obtain ⟨kill,hit,whole⟩ := h.drop hd ne ic
  obtain ⟨t,pt,ltp,room⟩ := stride hd h.1.upper wide
    (le_trans (Nat.sub_le (μ d) 1) (h.1.upper d hd))
  have hs : ∀ e ∈ (orders L).erase d, 0 < e ∧ e ≠ d :=
    fun e he => ⟨(orders_mem.mp (mem_erase.mp he).2).1,(mem_erase.mp he).1⟩
  exact ⟨t,pt,ltp,leading (orders_mem.mp hd).1 hs kill hit whole pos bound room⟩

end
end Shortest.Frequency
