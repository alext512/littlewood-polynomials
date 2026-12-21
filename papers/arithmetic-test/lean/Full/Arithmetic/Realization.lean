import Arithmetic.Budget

/-! Synthesis with explicit remaining analytic inputs. The threshold is
uniform over the length, order, reflection flag, real test level and class. -/
namespace Arithmetic
open Finset Polynomial Filter
noncomputable section

def basePoly (m k : ℕ) (a : ℝ) :=
  tablePoly (orderPoly m k) (listPoly (retained m k a))

def strongPoly (m k : ℕ) :=
  tablePoly (orderPoly m k) (listPoly (extra m k))

def CloseAt (m : ℕ) : Prop :=
  ∀ n k, InBlock m n → 0 < k → k ≤ cap m → ∀ a, Allowed m a →
    Close n (basePoly m k a) (strongPoly m k) (energyBound m) (delta m a / 2)

def PreparedAt (m : ℕ) : Prop :=
  ∀ n k r, InBlock m n → ∀ a, Allowed m a →
    ∀ G, Success m n k r a (1-margin m a) G →
      ∃ H w, Prepared n k r (orderPoly m k) (listPoly (retained m k a))
        G (strongPoly m k) H w (delta m a / 2)

variable {m n k b : ℕ} {a : ℝ} {S : ℤ[X]} {s : Finset ℕ} {r : Bool} {G : ℤ[X]}

theorem base_dvd_strong (k : ℕ) (hm : 2 ≤ m) (ha : Allowed m a) :
    basePoly m k a ∣ strongPoly m k :=
  mul_dvd_mul_left _ (mul_dvd_mul_left _ (list_dvd (retained_sub_extra hm ha.1)))

theorem width_count (m : ℕ) : (block m : ℝ) ^ eps m = Real.exp (width m) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast block_pos m : (0:ℝ) < block m),
    width,scale,mul_comm]

theorem width_energy : ∀ᶠ m : ℕ in atTop, energyBound m ≤ Real.exp (width m) := by
  simpa only [one_mul,energyBound] using poly_le_width 32 (by norm_num : (0:ℝ) < 1)

theorem realize_cost (hm : Room m) (hn : InBlock m (b+b)) (ha : Allowed m a)
    (he : energyBound m ≤ Real.exp (width m)) :
    Real.log 4 + energyBound m + (block m : ℝ)^eps m ≤ delta m a / 2 * b / 2 := by
  have hh := hm.1
  have hM : 0 < scale m := scale_pos (by omega)
  have he' : (32:ℝ) ≤ Real.exp (width m) := by
    refine le_trans ?_ he
    have h : (32:ℝ) ≤ m := by exact_mod_cast (show 32 ≤ m by omega)
    exact h.trans (le_self_pow₀ (by linarith) (by decide : (32:ℕ) ≠ 0))
  have hl : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
  have hd := delta_pos m a
  have h2 : (block m : ℝ) ≤ b+b := by exact_mod_cast hn.1
  have h3 : Real.exp (width m) ^ 2 ≤ (block m : ℝ) * delta m a := by
    rw [sq,← Real.exp_add,delta_exp]
    exact Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right ha.1 hM.le) _)
  rw [width_count]
  nlinarith [mul_le_mul_of_nonneg_right h2 hd.le]

theorem class_count (hm : Room m) (he : energyBound m ≤ Real.exp (width m))
    (hc : CloseAt m) (ht : PreparedAt m) (hn : InBlock m n) (ha : Allowed m a)
    (h : Success m n k r a (1-margin m a) G) : Many m n k r a G := by
  obtain ⟨b,rfl⟩ := h.even
  obtain ⟨H,w,hp⟩ := ht _ _ _ hn _ ha _ h
  have hk : k ≤ 2*block m := (hm.order_le h.2.1).trans (by omega)
  have hh := hm.1
  have hb := Fourier.budget_table hm hn h.2.1 (retained_sub_extra (by omega) ha.1)
  have hd : (X-1)^k ∣ orderPoly m k := dvd_mul_right _ _
  refine Fourier.exact_count hn.pos (order_monic (by omega) hk) (list_monic _)
    (reverse_order (by omega) hk) (reverse_list _ fun _ hi => powers_primePow hi) hd
    (by have := delta_pos m a; positivity) (by positivity) hb
    (hc _ _ hn h.1 h.2.1 _ ha) (base_dvd_strong _ (by omega) ha) ?_ hp
  exact (add_le_add_right (add_le_add_left hb.size _) _).trans (realize_cost hm hn ha he)

theorem counts_of_close_prepared (hc : ∀ᶠ m : ℕ in atTop, CloseAt m)
    (ht : ∀ᶠ m : ℕ in atTop, PreparedAt m) :
    ∀ᶠ m : ℕ in atTop, CountsAt m := by
  filter_upwards [room_eventually,width_energy,hc,ht] with m hm he hc ht
  exact fun _ _ _ hn _ _ ha _ h => class_count hm he hc ht hn ha h

end
end Arithmetic
