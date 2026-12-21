import Arithmetic.NoDivision
import Arithmetic.PolynomialWords

/-! When there are at least n remainder coordinates, the outer test is
already exact for the at-least problem. Every strict interior is empty. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {r : Bool} {P G : ℤ[X]} {s : Finset ℕ}

theorem odd_unit {z : ℤ} (hz : Odd z) (hc : |(z:ℝ)| ≤ c) (hu : c ≤ 1) :
    (z = 1 ∨ z = -1) ∧ c = 1 := by
  have hh : |z| ≤ 1 := by exact_mod_cast hc.trans hu
  obtain ⟨t,ht⟩ := hz
  obtain ⟨hl,hh⟩ := abs_le.mp hh
  have he : z = 1 ∨ z = -1 := by omega
  refine ⟨he,le_antisymm hu ?_⟩
  rcases he with rfl|rfl <;> simpa using hc

theorem Feasible.saturated (hn : 0 < n) (hp : P.Monic)
    (hrev : P.reverse = C ((-1:ℤ)^k) * P) (hs : ∀ i ∈ s, 0 < i)
    (hd : n ≤ (P*listPoly s).natDegree) (hc : c ≤ 1)
    (h : Feasible n r P (listPoly s) G c) :
    let H := P * (G %ₘ listPoly s)
    c = 1 ∧ Littlewood n H ∧ Meets r n k H.coeff ∧
      P ∣ H ∧ P*listPoly s ∣ H - P*G := by
  obtain ⟨ha,w,hb,hw⟩ := h
  obtain ⟨_,hH,he⟩ := exact_representative hn hp hrev hs hd ha hw
  let H := P * (G %ₘ listPoly s)
  have hu (j : ℕ) (hj : j < n) :
      (H.coeff j = 1 ∨ H.coeff j = -1) ∧ c = 1 := by
    have hc' := hb _ hj
    rw [he j hj] at hc'
    exact odd_unit (hH.odd hj) hc' hc
  have hx : H.coeff (n-1) ≠ 0 := by
    rcases (hu (n-1) (by omega)).1 with h|h <;> omega
  have ht := le_natDegree_of_ne_zero hx
  have h₀ : H.natDegree ≤ n-1 := hH.1
  exact ⟨(hu _ hn).2,⟨by change H.natDegree + 1 = n; omega,fun j hj => (hu j hj).1⟩,
    hH.meets hn,hH.dvd,hH.2.2.1⟩

theorem Box.saturated (hm : 0 < m) (hn : InBlock m n) (hc : c ≤ 1)
    (hd : n ≤ (orderPoly m k * listPoly (retained m k a)).natDegree)
    (h : Box m n k r a c) :
    c = 1 ∧ AtLeast n k r := by
  obtain ⟨G,hG⟩ := h
  have hk := (hG.strict_order hn.pos).le.trans hn.2.le
  obtain ⟨hx,hP,hr,hp,_⟩ := hG.2.2.saturated hn.pos (order_monic hm hk)
    (reverse_order hm hk) (fun _ hd => (powers_primePow hd).pos) hd hc
  obtain ⟨f,hf⟩ := hP.unique.exists
  rw [← hf] at hr hp
  rw [encode_coeff] at hr
  have ht : (X-1)^k ∣ orderPoly m k := dvd_mul_right _ _
  exact ⟨hx,f,Symmetry.divisibility.mpr (ht.trans hp),hr⟩

theorem saturated_iff (hm : 0 < m) (hn : InBlock m n) (hk : 0 < k) (hc : k ≤ cap m)
    (hd : n ≤ (orderPoly m k * listPoly (retained m k a)).natDegree) :
    (Box m n k r a 1 ↔ AtLeast n k r) ∧
      ∀ c < (1:ℝ), ¬Box m n k r a c :=
  ⟨⟨fun h => (h.saturated hm hn le_rfl hd).2,fun h => finite_necessity hm hn hk hc h a⟩,
    fun _ h hB => h.ne (hB.saturated hm hn h.le hd).1⟩

end
end Arithmetic
