import Arithmetic.Lone
import Arithmetic.Symmetrize
import Arithmetic.Resultant

/-! A bounded replacement for one missing prime. Integral symmetrization
after a multiple-of-four correction keeps the binary quotient intact. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m k n p l : ℕ} {s : Finset ℕ} {P D H : ℤ[X]} {c : ℝ} {r : Bool}

theorem Roster.monic (hs : Roster m k s) : (orderPoly m k).Monic := by
  have := hs.room.1
  exact order_monic (by omega) ((hs.room.order_le hs.bound).trans (by omega))

theorem Roster.rev (hs : Roster m k s) :
    (orderPoly m k).reverse = C ((-1:ℤ)^k) * orderPoly m k := by
  have := hs.room.1
  exact reverse_order (by omega) ((hs.room.order_le hs.bound).trans (by omega))

theorem Roster.free_base (hs : Roster m k s) (hn : InBlock m n)
    (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    ∃ B, Lift n k true (orderPoly m k) 1 0 B := by
  have ha : Admissible n true (orderPoly m k) (listPoly ∅) 0 :=
    ⟨⟨hq.choose,hq.choose_spec,by simp [listPoly]⟩,fun _ => by simp [ClassMirror,listPoly]⟩
  simpa only [listPoly,prod_empty] using ha.lift hn.pos hs.monic hs.rev
    (by simp) (hs.room.grade hn hs.bound (empty_subset _))

theorem Roster.from_fixed (hs : Roster m k s) (hn : InBlock m n)
    (hd : (orderPoly m k) ∣ D) (hD : D.natDegree ≤ n-1)
    (hb : D.map modTwo = ones F₂ n) (hr : turn k (n-1) D = D) :
    ∃ G, D = orderPoly m k * G ∧ Admissible n r (orderPoly m k) (listPoly s) G := by
  obtain ⟨G,rfl⟩ := hd
  refine ⟨G,rfl,⟨G.map modTwo,by rw [← Polynomial.map_mul,hb],by simp⟩,fun _ => ?_⟩
  have hz : G ≠ 0 := by
    rintro rfl
    rw [mul_zero,Polynomial.map_zero] at hb
    exact (ones_exact F₂ hn.pos).1 hb.symm
  rw [natDegree_mul hs.monic.ne_zero hz] at hD
  have hg : G.natDegree ≤ n-1-(orderPoly m k).natDegree := by omega
  rw [turn_mul hs.rev (by omega) hg] at hr
  have he := mul_left_cancel₀ hs.monic.ne_zero hr
  rw [classMirror_iff (fun _ hd => (hs.primePow hd).pos)]
  intro d hd z hz
  rw [← eval_reflect (hz.ne_zero (hs.primePow hd).ne_zero) hg,he]

theorem eval_average_le (hH : H.natDegree ≤ l)
    (he : 2*D = H + turn k l H)
    (hh : ∀ z : ℂ, IsPrimitiveRoot z p → ‖aeval z H‖ ≤ c) (hp : 0 < p) :
    ∀ z : ℂ, IsPrimitiveRoot z p → ‖aeval z D‖ ≤ c := by
  intro z hz
  have hu : ‖aeval z (turn k l H)‖ = ‖aeval z⁻¹ H‖ := by
    rw [turn,map_mul,aeval_C,eval_reflect (hz.ne_zero hp.ne') hH,norm_mul,norm_mul,norm_pow,
      primitive_norm hp hz,one_pow,one_mul]
    simp
  have he' := congrArg (aeval z) he
  rw [map_mul,map_ofNat,map_add] at he'
  have hl := norm_add_le (aeval z H) (aeval z (turn k l H))
  rw [hu,← he',norm_mul,Complex.norm_ofNat] at hl
  linarith [hh z hz,hh _ hz.inv]

theorem even_correction {B : ℤ[X]} (hd : 2*P ∣ D-B) :
    D.map modTwo = B.map modTwo := by
  obtain ⟨A,hA⟩ := hd
  have ht := congrArg (Polynomial.map modTwo) hA
  have he : (2:F₂[X]) = 0 := by
    simpa using CharP.cast_eq_zero (F₂[X]) 2
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_ofNat,he,zero_mul,zero_mul] at ht
  exact sub_eq_zero.mp ht

def fee (k p : ℕ) : ℝ := 4 * (↑(p^(k/p.totient+1):ℕ)) * (p:ℝ)

theorem Lone.upper (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n)
    (hmiss : ¬p ∣ n) (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    ∃ G, Admissible n r (orderPoly m k) (listPoly s) G ∧
      ∀ z : ℂ, IsPrimitiveRoot z p → ‖aeval z (orderPoly m k * G)‖ ≤ fee k p := by
  obtain ⟨B,hB⟩ := hs.free_base hn hq
  have hc := hp.scalar hs (hp.missing hs hmiss hq)
  obtain ⟨R,hR,he⟩ := round_step hp.prime.pos hc (pow_pos hp.prime.pos _) (-B.map toReal)
  let H := 4*orderPoly m k*R + B
  have hh : H.natDegree ≤ n-1 := by
    have hg := hs.room.grade hn hs.bound hs.sub
    have hl := natDegree_le_of_dvd (show cyclotomic p ℤ ∣ listPoly s from
      dvd_prod_of_mem _ hp.mem) (list_monic _).ne_zero
    rw [natDegree_cyclotomic] at hl
    apply natDegree_add_le _ _ |>.trans
    apply max_le _ hB.1
    refine natDegree_mul_le.trans ?_
    have ht : (4*orderPoly m k).natDegree ≤ (orderPoly m k).natDegree := by
      simpa only [natDegree_ofNat,zero_add] using
        (natDegree_mul_le (p := (4:ℤ[X])) (q := orderPoly m k))
    omega
  have hd : 4*orderPoly m k ∣ H-B := by rw [show H = _ from rfl,add_sub_cancel_right]; exact dvd_mul_right _ _
  obtain ⟨D,hD,ha⟩ := average_four hs.rev hB.1 hh (hB.2.2.2 rfl) hd
  have hu : orderPoly m k ∣ D := by
    simpa using dvd_add ((dvd_mul_left _ _).trans ha) hB.dvd
  have hq' := (even_correction ha).trans hB.2.1
  obtain ⟨G,hG,hg⟩ := hs.from_fixed (r := r) hn hu (average_le hh hD) hq' (average_fixed hD)
  refine ⟨G,hg,?_⟩
  rw [← hG]
  apply eval_average_le hh hD _ hp.prime.pos
  intro z hz
  have hv := he z hz
  rw [sub_neg_eq_add,← Polynomial.map_add,rC_toReal,eval_toC] at hv
  exact hv

end
end Arithmetic
