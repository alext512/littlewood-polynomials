import Arithmetic.Synthetic

/-! The deleted action is a geometric sequence. Nonvanishing of the
sequence implies nonvanishing at the initial site and hence a lower bound
for the product over all primitive roots of the same order. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d D : ℕ} {u : ℕ → ℂ} {g : ℕ → ℤ} {p f : ℕ → ℕ} {z : ℂ}

theorem eigen (h : drive (X-C z) u = 0) (A : ℂ[X]) (i : ℕ) :
    drive A u i = eval z A * u i := by
  have he := congrFun (drive_kill X_sub_C_dvd_sub_C_eval h (Q := A-C (eval z A))) i
  rw [drive_sub,Pi.sub_apply,drive_C] at he
  exact sub_eq_zero.mp he

theorem eigen_ne (h : drive (X-C z) u = 0) (hu : u ≠ 0) : u 0 ≠ 0 := by
  intro h0
  apply hu
  funext i
  have he := eigen h (X^i) 0
  rwa [drive_Xpow,zero_add,h0,mul_zero] at he

structure Chain (D : ℕ) (p f : ℕ → ℕ) (g : ℕ → ℤ) : Prop where
  ge : ∀ i ∈ Icc 1 D, p i ≤ f i
  le : ∀ i ∈ Icc 1 D, f i ≤ D
  kill : drive ((layers D f).map toC) (intSeq g) = 0
  detect : ∀ d ∈ Icc 1 D, p d < f d →
    ∃ z, IsPrimitiveRoot z d ∧ drive (deleted D d f z) (intSeq g) ≠ 0

theorem Limited.chain (h : Limited (minimal (intSeq g)) D) (hp : ∀ i ∈ Icc 1 D, p i ≤ D) :
    Chain D p (raised (minimal (intSeq g)) p) g := by
  refine ⟨fun i _ => raised_ge _ _ i,fun i hi => h.raised_le (hp i hi),
    (minimal_dvd _ _).mp (h.dvd_raised p),?_⟩
  intro d hd hu
  obtain ⟨z,hz,he⟩ := raised_at (mem_Icc.mp hd).1 hu
  refine ⟨z,hz,?_⟩
  rw [Ne,← minimal_dvd]
  exact not_dvd_deleted hd hz (fun i hi => h.raised_le (hp i hi)) (Nat.zero_le _ |>.trans_lt hu) h.ne he

theorem Chain.eigen (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d)
    (hz : IsPrimitiveRoot z d) :
    drive (X-C z) (drive (deleted D d f z) (intSeq g)) = 0 := by
  rw [← drive_mul,layers_deleted hd hz ((Nat.zero_le _).trans_lt hu),h.kill]

theorem Chain.lower (h : Chain D p f g) (hd : d ∈ Icc 1 D) (hu : p d < f d) :
    1 ≤ ∏ z ∈ primitiveRoots d ℂ, ‖drive (deleted D d f z) (intSeq g) 0‖ := by
  have hd0 := (mem_Icc.mp hd).1
  obtain ⟨w,hw,hn⟩ := h.detect d hd hu
  have h0 := eigen_ne (h.eigen hd hu hw) hn
  have he (z : ℂ) (hz : IsPrimitiveRoot z d) := trace_eq
    (layers_deleted hd hz ((Nat.zero_le _).trans_lt hu)) g
  have hc : ¬cyclotomic d ℤ ∣ tracePoly (layers D f) g := by
    rwa [cyclo_dvd_iff hd0 hw,he w hw]
  refine (product_one_le hd0 hc).trans_eq ?_
  exact prod_congr rfl fun z hz => by rw [he z ((mem_primitiveRoots hd0).mp hz)]

end
end Arithmetic
