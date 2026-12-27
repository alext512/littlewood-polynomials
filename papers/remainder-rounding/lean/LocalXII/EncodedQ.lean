import LocalXII.NextPlan

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Input
variable {U V J : ℤ[X]} {a : Data}
theorem written {ι : Type} {f : ι → ℝ} (pos : 0 < q)
    (div : q ≤ 2^v) (small : ∀ i, |f i| ≤ 2^u) (int : ∀ i, Whole q (f i)) :
    SignReserve.Short (u+v) f := by
  refine ⟨q,by positivity,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast div.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left v u))
  intro i
  obtain ⟨t,e⟩ := int i
  refine ⟨t,?_,by rw [e,Int.cast_natCast,mul_comm]⟩
  have a : |(t:ℝ)| ≤ 2^(u+v) := by
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)),pow_add,mul_comm]
    exact mul_le_mul (small _) (by exact_mod_cast div) (by positivity) (by positivity)
  exact_mod_cast a

structure StoredQ (D n : ℕ) (mode : Option ℤ) (x : Data) (u v q : ℕ) : Prop where
  bytes : Stored u D n mode x
  pos : 0 < q
  budget : q ≤ 2^v
  den : Covers q D n mode x.logs

theorem StoredQ.entries {i : Entry} (h : StoredQ D n mode a u v q) (e : i ∈ a.logs) :
    SignReserve.Short (u+v) i.A.coeff ∧
    Bits u i.U ∧ Bits u i.V ∧ Bits u (i.inc D) ∧
    SignReserve.Short (u+v) (i.diff D n).coeff := by
  have b := h.bytes.entries.all i e
  exact ⟨written h.pos h.budget b.aim (h.den.args i e),b.selected,b.inverse,b.edit,
    written h.pos h.budget b.field (h.den.changes i e)⟩

end Cost

end
end LocalXII
