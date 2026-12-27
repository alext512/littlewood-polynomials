import LocalXII.BoxRun

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

open Resources

structure Case where
  D : ℕ
  n : ℕ
  u : ℕ

def Case.size (x : Case) := x.D + x.n + x.u

/-- Cost of the initial solve plus all n site budgets, even without sharing. -/
def batch (D n u c : ℕ) :=
  linear n (D+n) (lpBits D n u) + n * (D+n+Spec.digits n+prefixCap D n u+2)^c

theorem batch_cap (c : ℕ) :
    ∃ e : ℕ, ∀ D n u, batch D n u c ≤ (D+n+u+2)^e := by
  have p : Poly Case.size Case.D := field fun x => by unfold Case.size; omega
  have t : Poly Case.size Case.n := field fun x => by unfold Case.size; omega
  have s : Poly Case.size Case.u := field fun x => by unfold Case.size; omega
  have b : Poly Case.size (fun i => lpBits i.D i.n i.u) :=
    (((fix 2).times s).plus (p.table t.length)).plus (fix 2)
  have f : Poly Case.size (fun i => vectorBits i.D i.n i.u) :=
    (t.minor (((p.plus t).plus t).plus (b.plus b))).plus s
  have m : Poly Case.size fun i => batch i.D i.n i.u c :=
    (t.linear (p.plus t) b).plus
      (t.times (((((p.plus t).plus t.length).plus ((p.table t.length).plus f)).plus (fix 2)).raise c))
  obtain ⟨e,h⟩ := m
  exact ⟨e,fun D n u => h ⟨D,n,u⟩⟩

theorem inv_width {A : ℝ} (hd : 2 ≤ D) (sl : Slack P n H W mode δ)
    (pa : 1 ≤ A) (pay : P₀ D*(A+logSlack δ) ≤ n*δ) :
    ⌈δ⁻¹⌉₊ ≤ n := by
  have ld := log_lower sl.pos sl.upper
  have h : 1 ≤ 2*(D:ℝ) := by exact_mod_cast (show 1 ≤ 2*D by omega)
  have high : 1 ≤ (n:ℝ)*δ := (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n:=90) h) (by linarith)).trans pay
  rw [Nat.ceil_le,← one_div,div_le_iff₀ sl.pos]
  exact high

theorem batch_output :
    ∃ c e : ℕ, ∀ {D n d u a b : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {A δ : ℝ} {mode : Option ℤ} {H : ℕ → ℤ} {W : ℕ → ℝ},
      Signed L d → GcdOf L d G → 2 ≤ D → d ≤ D → (layers D m).natDegree ≤ D →
      Offer m (LocalXII.spectrum G) D n A → Slack (layers D m) n H W mode δ →
      P₀ D*(A+logSlack δ) ≤ n*δ → Form a b u δ → Bits u (pack n H %ₘ layers D m) →
      let B := (D+⌈δ⁻¹⌉₊+Spec.digits n+prefixCap D n u+2)^c
      FullLedger D n d u a b δ A mode m L G H B ∧
      linear n (D+n) (lpBits D n u) + n*B ≤ (D+n+u+2)^e := by
  obtain ⟨c,out⟩ := full_output
  obtain ⟨e,b⟩ := batch_cap c
  refine ⟨c,e,?_⟩
  intro D n d u a r m L G A δ mode H W h g hd dd sz p s pay form cap
  refine ⟨out h g hd dd sz p s pay form cap,le_trans ?_ (b D n u)⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by have := inv_width hd s p.one pay; omega) _

end Full

end
end LocalXII
