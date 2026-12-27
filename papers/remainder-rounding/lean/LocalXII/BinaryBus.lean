import LocalXII.Synchronous

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

def tower (spos : 0 < s) (pt : ι) (wire : Fin s → ι) : ℕ → ℕ → (ι → B) → Bus s → B
  | 0,_ => initial s
  | e+1,m => fun x =>
    let half := tower spos pt wire e (m/2) x
    let row := Sum.elim x half
    recombine spos pt wire m (Sum.elim row (square row))

theorem tower_cost (spos : 0 < s) (pt : ι) (wire : Fin s → ι) (e m : ℕ) :
    Gates (tower (B:=B) spos pt wire e m) (e*(4*s+2)) := by
  induction e generalizing m with
  | zero => rw [tower,zero_mul]; exact initial_cost
  | succ e ih =>
    rw [tower,show (e+1)*(4*s+2) = e*(4*s+2)+(1+(4*s+1)) by ring]
    exact (ih (m/2)).keep.chain (square_cost.keep.chain (recombine_cost spos pt wire m))

structure Loaded (s : ℕ) (pt : ι) (wire : Fin s → ι) (x : ι → B)
    (ev : ℝ[X] →+* B) (f : ℕ → ℝ) : Prop where
  monomial : x pt = ev X
  input : ∀ i : Fin s, x (wire i) = ev (C (f i.val))

theorem tower_row (spos : 0 < s) {pt : ι} {wire : Fin s → ι} {x : ι → B}
    {ev : ℝ[X] →+* B} {f : ℕ → ℝ} (h : Loaded s pt wire x ev f) (e m : ℕ) :
    tower spos pt wire e m x none = (roll ev s f e m).power ∧
    ∀ r : Fin s, tower spos pt wire e m x (some r) = (roll ev s f e m).cells r.val := by
  induction e generalizing m with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ e ih =>
    obtain ⟨pow₀,cells⟩ := ih (m/2)
    simp only [tower,roll,double,recombine,wave,external,power,phase,square,
      Sum.elim_inl,Sum.elim_inr,pow₀,cells,h.monomial,h.input,addr]
    exact ⟨trivial,fun _ => trivial⟩

theorem tower_represents (spos : 0 < s) {pt : ι} {wire : Fin s → ι} {x : ι → B}
    {ev : ℝ[X] →+* B} {f : ℕ → ℝ} (h : Loaded s pt wire x ev f) (fit : m < 2^e) :
    tower spos pt wire e m x none = ev (X^m) ∧
    ∀ r : Fin s, tower spos pt wire e m x (some r) = ev (timed s f r.val m) := by
  obtain ⟨a,b⟩ := tower_row spos h e m
  obtain ⟨u,v⟩ := roll_value ev s f fit
  exact ⟨a.trans u,fun r => (b r).trans (v r.val)⟩

end Circuit

end
end LocalXII
