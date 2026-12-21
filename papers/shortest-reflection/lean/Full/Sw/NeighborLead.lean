import Sw.NeighborPrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

theorem charged (pc : 0 < D) (pay : Pays d (fieldP s μ) D) (hd : 0 < d) (hs : ∀ e ∈ s, 0 < e ∧ e ≠ d)
    (kill : act (phi d) (act (phi d ^ b) (act (fieldP s μ) a)) = 0)
    (hit : act (phi d ^ b) (act (fieldP s μ) a) ≠ 0)
    (whole : Integral (act (phi d ^ b) (act (fieldP s μ) a)))
    (pos : 0 ≤ H) (bound : Bound n a H) (len : radius d s μ + b*(h*d) ≤ n) :
    (h:ℝ)^b ≤ d*((D:ℝ)*(2^b*H)) := by
  obtain ⟨v,hv,nv,iv,eq⟩ := expose hd pc pay kill hit whole
  have hj : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  obtain ⟨j,hj⟩ := hj
  rw [(period hv).remainder j] at hj
  have high := iv.large hj
  have close := (bound.diff len).scale (D)
  have f := (eq h)
  have target := op_phi (C ((h^b:ℕ):ℤ)) hv
  have fit : j%d + d + (∑ e ∈ s, μ e*(d*e)) ≤ radius d s μ := by
    have hm := Nat.mod_lt j hd
    unfold radius
    omega
  have test := isolation hd hs f target
    (show (0:ℝ) ≤ D*(2^b*H) by positivity)
    (by rw [sub_add_cancel]; exact close) fit
  rw [act_C,norm_mul] at test
  simp at test
  exact le_trans (le_mul_of_one_le_right (by positivity) high) test

theorem compare (h : Tight (orders L) L a m μ)
    (hd : d ∈ orders L) (hp : Nat.Prime p) (eq : d = p^(j+1)) (ne : m d < μ d)
    (ic : Integral (act (fieldP (orders L) m) a))
    (bound : Bound n a ((2^G)⁻¹)) (wide : 12*L^4 ≤ n) :
    let b := μ d - 1
    (G:ℝ) + b*(lg n - lg (6*max 1 b*d)) - lg d ≤
      ∑ e ∈ (orders L).erase d, lg (payAt d e (μ e)) := by
  obtain ⟨kill,hit,whole⟩ := h.drop hd ne ic
  obtain ⟨t,pt,ltp,room⟩ := stride hd h.1.upper wide
    (le_trans (Nat.sub_le (μ d) 1) (h.1.upper d hd))
  have hs : ∀ e ∈ (orders L).erase d, 0 < e ∧ e ≠ d :=
    fun e he => ⟨(orders_mem.mp (mem_erase.mp he).2).1,(mem_erase.mp he).1⟩
  have pos : ∀ e ∈ (orders L).erase d, 0 < payAt d e (μ e) :=
    fun e he => (eligible hp eq (hs e he).1 (hs e he).2 _).2
  have pd := (orders_mem.mp hd).1
  have pl := pd.trans_le (orders_mem.mp hd).2
  have pn : 0 < n := lt_of_lt_of_le (by positivity) wide
  dsimp only
  rw [← lg_prod pos]
  refine measure pd pn (prod_pos pos) ltp (charged (prod_pos pos) ?_
    pd hs kill hit whole (by positivity) bound room)
  exact Pays.multi (fun e he => (eligible hp eq (hs e he).1 (hs e he).2 _).1)

end Neighbor

end
end Shortest.Frequency
