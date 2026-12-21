import Sw.Wave

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Spectrum

variable {d n k : ℕ} {u : Seq ℂ} {z : ℂ} {P Q : ℂ[X]} {S : Submodule ℂ (Seq ℂ)}

theorem phi_split (hd : 0 < d) (k : ℕ) :
    cyclotomic d ℂ ^ k = ∏ z ∈ primitiveRoots d ℂ, (X-C z)^k := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),prod_pow]

theorem resolves_phi (hd : 0 < d) (b : ∀ z : ℂ, IsPrimitiveRoot z d → ∀ i < k, wave z i ∈ S) :
    Resolves S (cyclotomic d ℂ ^ k) := by
  rw [phi_split hd]
  refine resolves_all _ _ ?_ ?_
  · intro z hz
    have e := (mem_primitiveRoots hd).mp hz
    exact resolves_root (e.ne_zero hd.ne') (b z e)
  intro x _ y _ h
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

theorem phi_coprime (hd : 0 < d) (hn : 0 < n) (dif : d ≠ n) (k l : ℕ) :
    IsCoprime (cyclotomic d ℂ ^ k) (cyclotomic n ℂ ^ l) := by
  rw [phi_split hd,phi_split hn]
  refine IsCoprime.prod_left fun z hz => IsCoprime.prod_right fun x hx => ?_
  have h : z ≠ x := by
    rintro rfl
    exact dif (((mem_primitiveRoots hd).mp hz).unique ((mem_primitiveRoots hn).mp hx))
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

def sources (s : Frame) (k : ℕ) (f : Tag → ℕ) : Set (Seq ℂ) :=
  {u | (∃ i < k, u = fun j : ℕ => (j:ℂ)^i) ∨
    (∃ v ∈ s.tests, ∃ z : ℂ, IsPrimitiveRoot z (idx v) ∧ ∃ i < f v, u = wave z i)}

def listSpace (s : Frame) (k : ℕ) (f : Tag → ℕ) :=
  Submodule.span ℂ (sources s k f)

def rootsPoly (s : Frame) (k : ℕ) (f : Tag → ℕ) : ℤ[X] :=
  (X-1)^k * s.mult f

theorem factored (s : Frame) (k : ℕ) (f : Tag → ℕ) :
    (rootsPoly s k f).map (Int.castRingHom ℂ) =
    (X-1)^k * ∏ v ∈ s.tests, cyclotomic (idx v) ℂ ^ f v := by
  simp only [rootsPoly,Frame.mult,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_prod,factor,phi,map_cyclotomic]


theorem span_forward {s : Frame} {f : Tag → ℕ} (h : act (rootsPoly s k f) u = 0) :
    u ∈ listSpace s k f := by
  rw [←agrees,factored] at h
  have a : Resolves (listSpace s k f) ((X-1)^k) := by
    rw [← C_1 (R:=ℂ)]
    apply resolves_root one_ne_zero
    intro i hi
    exact Submodule.subset_span (s:=sources s k f) (Or.inl ⟨i,hi,by funext j; simp [wave]⟩)
  refine a.product (resolves_all _ _ ?_ ?_) ?_ u h
  · intro v hv
    apply resolves_phi (idx_pos hv)
    intro z hz i hi
    exact Submodule.subset_span (s:=sources s k f) (Or.inr ⟨v,hv,z,hz,i,hi,rfl⟩)
  · intro v hv w hw ne
    exact phi_coprime (idx_pos hv) (idx_pos hw) (fun e => ne (s.unique hv hw e)) _ _
  · rw [←cyclotomic_one]
    exact IsCoprime.prod_right fun v hv =>
      phi_coprime one_pos (idx_pos hv) (idx_gt (Frame.member.mp hv).1).ne _ _

end Spectrum

end
end Shortest.Frequency
